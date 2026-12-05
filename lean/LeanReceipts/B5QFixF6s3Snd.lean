import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/-- B5QFixF6s3Snd: the getD-interval chain family v4b (the bounded chunk
decides, the data-list getD form, the forward forall_trans chaining). -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000


/-- THE GETD-INTERVAL CHAIN FOR F6s3_sound_true (46792 elements, intervals of 200). -/

theorem v4s3_base : forall j : Nat, j < 0 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

theorem v4s3_chunk_0 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (0 + t) default)) = true := by decide

theorem v4s3_step_0 : forall j : Nat, 0 <= j -> j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 0 200 v4s3_chunk_0

theorem v4s3_chain_0 : forall j : Nat, j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 0 200 (Nat.le_add_right 0 200) v4s3_base v4s3_step_0

theorem v4s3_chunk_200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (200 + t) default)) = true := by decide

theorem v4s3_step_200 : forall j : Nat, 200 <= j -> j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 200 200 v4s3_chunk_200

theorem v4s3_chain_200 : forall j : Nat, j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 200 400 (Nat.le_add_right 200 200) v4s3_chain_0 v4s3_step_200

theorem v4s3_chunk_400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (400 + t) default)) = true := by decide

theorem v4s3_step_400 : forall j : Nat, 400 <= j -> j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 400 200 v4s3_chunk_400

theorem v4s3_chain_400 : forall j : Nat, j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 400 600 (Nat.le_add_right 400 200) v4s3_chain_200 v4s3_step_400

theorem v4s3_chunk_600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (600 + t) default)) = true := by decide

theorem v4s3_step_600 : forall j : Nat, 600 <= j -> j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 600 200 v4s3_chunk_600

theorem v4s3_chain_600 : forall j : Nat, j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 600 800 (Nat.le_add_right 600 200) v4s3_chain_400 v4s3_step_600

theorem v4s3_chunk_800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (800 + t) default)) = true := by decide

theorem v4s3_step_800 : forall j : Nat, 800 <= j -> j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 800 200 v4s3_chunk_800

theorem v4s3_chain_800 : forall j : Nat, j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 800 1000 (Nat.le_add_right 800 200) v4s3_chain_600 v4s3_step_800

theorem v4s3_chunk_1000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1000 + t) default)) = true := by decide

theorem v4s3_step_1000 : forall j : Nat, 1000 <= j -> j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1000 200 v4s3_chunk_1000

theorem v4s3_chain_1000 : forall j : Nat, j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1000 1200 (Nat.le_add_right 1000 200) v4s3_chain_800 v4s3_step_1000

theorem v4s3_chunk_1200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1200 + t) default)) = true := by decide

theorem v4s3_step_1200 : forall j : Nat, 1200 <= j -> j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1200 200 v4s3_chunk_1200

theorem v4s3_chain_1200 : forall j : Nat, j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1200 1400 (Nat.le_add_right 1200 200) v4s3_chain_1000 v4s3_step_1200

theorem v4s3_chunk_1400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1400 + t) default)) = true := by decide

theorem v4s3_step_1400 : forall j : Nat, 1400 <= j -> j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1400 200 v4s3_chunk_1400

theorem v4s3_chain_1400 : forall j : Nat, j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1400 1600 (Nat.le_add_right 1400 200) v4s3_chain_1200 v4s3_step_1400

theorem v4s3_chunk_1600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1600 + t) default)) = true := by decide

theorem v4s3_step_1600 : forall j : Nat, 1600 <= j -> j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1600 200 v4s3_chunk_1600

theorem v4s3_chain_1600 : forall j : Nat, j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1600 1800 (Nat.le_add_right 1600 200) v4s3_chain_1400 v4s3_step_1600

theorem v4s3_chunk_1800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1800 + t) default)) = true := by decide

theorem v4s3_step_1800 : forall j : Nat, 1800 <= j -> j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1800 200 v4s3_chunk_1800

theorem v4s3_chain_1800 : forall j : Nat, j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1800 2000 (Nat.le_add_right 1800 200) v4s3_chain_1600 v4s3_step_1800

theorem v4s3_chunk_2000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2000 + t) default)) = true := by decide

theorem v4s3_step_2000 : forall j : Nat, 2000 <= j -> j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2000 200 v4s3_chunk_2000

theorem v4s3_chain_2000 : forall j : Nat, j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2000 2200 (Nat.le_add_right 2000 200) v4s3_chain_1800 v4s3_step_2000

theorem v4s3_chunk_2200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2200 + t) default)) = true := by decide

theorem v4s3_step_2200 : forall j : Nat, 2200 <= j -> j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2200 200 v4s3_chunk_2200

theorem v4s3_chain_2200 : forall j : Nat, j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2200 2400 (Nat.le_add_right 2200 200) v4s3_chain_2000 v4s3_step_2200

theorem v4s3_chunk_2400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2400 + t) default)) = true := by decide

theorem v4s3_step_2400 : forall j : Nat, 2400 <= j -> j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2400 200 v4s3_chunk_2400

theorem v4s3_chain_2400 : forall j : Nat, j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2400 2600 (Nat.le_add_right 2400 200) v4s3_chain_2200 v4s3_step_2400

theorem v4s3_chunk_2600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2600 + t) default)) = true := by decide

theorem v4s3_step_2600 : forall j : Nat, 2600 <= j -> j < 2800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2600 200 v4s3_chunk_2600

theorem v4s3_chain_2600 : forall j : Nat, j < 2800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2600 2800 (Nat.le_add_right 2600 200) v4s3_chain_2400 v4s3_step_2600

theorem v4s3_chunk_2800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2800 + t) default)) = true := by decide

theorem v4s3_step_2800 : forall j : Nat, 2800 <= j -> j < 3000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2800 200 v4s3_chunk_2800

theorem v4s3_chain_2800 : forall j : Nat, j < 3000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2800 3000 (Nat.le_add_right 2800 200) v4s3_chain_2600 v4s3_step_2800

theorem v4s3_chunk_3000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3000 + t) default)) = true := by decide

theorem v4s3_step_3000 : forall j : Nat, 3000 <= j -> j < 3200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3000 200 v4s3_chunk_3000

theorem v4s3_chain_3000 : forall j : Nat, j < 3200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3000 3200 (Nat.le_add_right 3000 200) v4s3_chain_2800 v4s3_step_3000

theorem v4s3_chunk_3200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3200 + t) default)) = true := by decide

theorem v4s3_step_3200 : forall j : Nat, 3200 <= j -> j < 3400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3200 200 v4s3_chunk_3200

theorem v4s3_chain_3200 : forall j : Nat, j < 3400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3200 3400 (Nat.le_add_right 3200 200) v4s3_chain_3000 v4s3_step_3200

theorem v4s3_chunk_3400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3400 + t) default)) = true := by decide

theorem v4s3_step_3400 : forall j : Nat, 3400 <= j -> j < 3600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3400 200 v4s3_chunk_3400

theorem v4s3_chain_3400 : forall j : Nat, j < 3600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3400 3600 (Nat.le_add_right 3400 200) v4s3_chain_3200 v4s3_step_3400

theorem v4s3_chunk_3600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3600 + t) default)) = true := by decide

theorem v4s3_step_3600 : forall j : Nat, 3600 <= j -> j < 3800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3600 200 v4s3_chunk_3600

theorem v4s3_chain_3600 : forall j : Nat, j < 3800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3600 3800 (Nat.le_add_right 3600 200) v4s3_chain_3400 v4s3_step_3600

theorem v4s3_chunk_3800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3800 + t) default)) = true := by decide

theorem v4s3_step_3800 : forall j : Nat, 3800 <= j -> j < 4000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3800 200 v4s3_chunk_3800

theorem v4s3_chain_3800 : forall j : Nat, j < 4000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3800 4000 (Nat.le_add_right 3800 200) v4s3_chain_3600 v4s3_step_3800

theorem v4s3_chunk_4000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4000 + t) default)) = true := by decide

theorem v4s3_step_4000 : forall j : Nat, 4000 <= j -> j < 4200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4000 200 v4s3_chunk_4000

theorem v4s3_chain_4000 : forall j : Nat, j < 4200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4000 4200 (Nat.le_add_right 4000 200) v4s3_chain_3800 v4s3_step_4000

theorem v4s3_chunk_4200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4200 + t) default)) = true := by decide

theorem v4s3_step_4200 : forall j : Nat, 4200 <= j -> j < 4400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4200 200 v4s3_chunk_4200

theorem v4s3_chain_4200 : forall j : Nat, j < 4400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4200 4400 (Nat.le_add_right 4200 200) v4s3_chain_4000 v4s3_step_4200

theorem v4s3_chunk_4400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4400 + t) default)) = true := by decide

theorem v4s3_step_4400 : forall j : Nat, 4400 <= j -> j < 4600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4400 200 v4s3_chunk_4400

theorem v4s3_chain_4400 : forall j : Nat, j < 4600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4400 4600 (Nat.le_add_right 4400 200) v4s3_chain_4200 v4s3_step_4400

theorem v4s3_chunk_4600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4600 + t) default)) = true := by decide

theorem v4s3_step_4600 : forall j : Nat, 4600 <= j -> j < 4800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4600 200 v4s3_chunk_4600

theorem v4s3_chain_4600 : forall j : Nat, j < 4800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4600 4800 (Nat.le_add_right 4600 200) v4s3_chain_4400 v4s3_step_4600

theorem v4s3_chunk_4800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4800 + t) default)) = true := by decide

theorem v4s3_step_4800 : forall j : Nat, 4800 <= j -> j < 5000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4800 200 v4s3_chunk_4800

theorem v4s3_chain_4800 : forall j : Nat, j < 5000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4800 5000 (Nat.le_add_right 4800 200) v4s3_chain_4600 v4s3_step_4800

theorem v4s3_chunk_5000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5000 + t) default)) = true := by decide

theorem v4s3_step_5000 : forall j : Nat, 5000 <= j -> j < 5200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5000 200 v4s3_chunk_5000

theorem v4s3_chain_5000 : forall j : Nat, j < 5200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5000 5200 (Nat.le_add_right 5000 200) v4s3_chain_4800 v4s3_step_5000

theorem v4s3_chunk_5200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5200 + t) default)) = true := by decide

theorem v4s3_step_5200 : forall j : Nat, 5200 <= j -> j < 5400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5200 200 v4s3_chunk_5200

theorem v4s3_chain_5200 : forall j : Nat, j < 5400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5200 5400 (Nat.le_add_right 5200 200) v4s3_chain_5000 v4s3_step_5200

theorem v4s3_chunk_5400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5400 + t) default)) = true := by decide

theorem v4s3_step_5400 : forall j : Nat, 5400 <= j -> j < 5600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5400 200 v4s3_chunk_5400

theorem v4s3_chain_5400 : forall j : Nat, j < 5600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5400 5600 (Nat.le_add_right 5400 200) v4s3_chain_5200 v4s3_step_5400

theorem v4s3_chunk_5600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5600 + t) default)) = true := by decide

theorem v4s3_step_5600 : forall j : Nat, 5600 <= j -> j < 5800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5600 200 v4s3_chunk_5600

theorem v4s3_chain_5600 : forall j : Nat, j < 5800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5600 5800 (Nat.le_add_right 5600 200) v4s3_chain_5400 v4s3_step_5600

theorem v4s3_chunk_5800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5800 + t) default)) = true := by decide

theorem v4s3_step_5800 : forall j : Nat, 5800 <= j -> j < 6000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5800 200 v4s3_chunk_5800

theorem v4s3_chain_5800 : forall j : Nat, j < 6000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5800 6000 (Nat.le_add_right 5800 200) v4s3_chain_5600 v4s3_step_5800

theorem v4s3_chunk_6000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6000 + t) default)) = true := by decide

theorem v4s3_step_6000 : forall j : Nat, 6000 <= j -> j < 6200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6000 200 v4s3_chunk_6000

theorem v4s3_chain_6000 : forall j : Nat, j < 6200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6000 6200 (Nat.le_add_right 6000 200) v4s3_chain_5800 v4s3_step_6000

theorem v4s3_chunk_6200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6200 + t) default)) = true := by decide

theorem v4s3_step_6200 : forall j : Nat, 6200 <= j -> j < 6400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6200 200 v4s3_chunk_6200

theorem v4s3_chain_6200 : forall j : Nat, j < 6400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6200 6400 (Nat.le_add_right 6200 200) v4s3_chain_6000 v4s3_step_6200

theorem v4s3_chunk_6400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6400 + t) default)) = true := by decide

theorem v4s3_step_6400 : forall j : Nat, 6400 <= j -> j < 6600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6400 200 v4s3_chunk_6400

theorem v4s3_chain_6400 : forall j : Nat, j < 6600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6400 6600 (Nat.le_add_right 6400 200) v4s3_chain_6200 v4s3_step_6400

theorem v4s3_chunk_6600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6600 + t) default)) = true := by decide

theorem v4s3_step_6600 : forall j : Nat, 6600 <= j -> j < 6800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6600 200 v4s3_chunk_6600

theorem v4s3_chain_6600 : forall j : Nat, j < 6800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6600 6800 (Nat.le_add_right 6600 200) v4s3_chain_6400 v4s3_step_6600

theorem v4s3_chunk_6800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6800 + t) default)) = true := by decide

theorem v4s3_step_6800 : forall j : Nat, 6800 <= j -> j < 7000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6800 200 v4s3_chunk_6800

theorem v4s3_chain_6800 : forall j : Nat, j < 7000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6800 7000 (Nat.le_add_right 6800 200) v4s3_chain_6600 v4s3_step_6800

theorem v4s3_chunk_7000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7000 + t) default)) = true := by decide

theorem v4s3_step_7000 : forall j : Nat, 7000 <= j -> j < 7200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7000 200 v4s3_chunk_7000

theorem v4s3_chain_7000 : forall j : Nat, j < 7200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7000 7200 (Nat.le_add_right 7000 200) v4s3_chain_6800 v4s3_step_7000

theorem v4s3_chunk_7200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7200 + t) default)) = true := by decide

theorem v4s3_step_7200 : forall j : Nat, 7200 <= j -> j < 7400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7200 200 v4s3_chunk_7200

theorem v4s3_chain_7200 : forall j : Nat, j < 7400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7200 7400 (Nat.le_add_right 7200 200) v4s3_chain_7000 v4s3_step_7200

theorem v4s3_chunk_7400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7400 + t) default)) = true := by decide

theorem v4s3_step_7400 : forall j : Nat, 7400 <= j -> j < 7600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7400 200 v4s3_chunk_7400

theorem v4s3_chain_7400 : forall j : Nat, j < 7600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7400 7600 (Nat.le_add_right 7400 200) v4s3_chain_7200 v4s3_step_7400

theorem v4s3_chunk_7600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7600 + t) default)) = true := by decide

theorem v4s3_step_7600 : forall j : Nat, 7600 <= j -> j < 7800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7600 200 v4s3_chunk_7600

theorem v4s3_chain_7600 : forall j : Nat, j < 7800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7600 7800 (Nat.le_add_right 7600 200) v4s3_chain_7400 v4s3_step_7600

theorem v4s3_chunk_7800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7800 + t) default)) = true := by decide

theorem v4s3_step_7800 : forall j : Nat, 7800 <= j -> j < 8000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7800 200 v4s3_chunk_7800

theorem v4s3_chain_7800 : forall j : Nat, j < 8000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7800 8000 (Nat.le_add_right 7800 200) v4s3_chain_7600 v4s3_step_7800

theorem v4s3_chunk_8000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (8000 + t) default)) = true := by decide

theorem v4s3_step_8000 : forall j : Nat, 8000 <= j -> j < 8200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8000 200 v4s3_chunk_8000

theorem v4s3_chain_8000 : forall j : Nat, j < 8200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8000 8200 (Nat.le_add_right 8000 200) v4s3_chain_7800 v4s3_step_8000

theorem v4s3_chunk_8200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (8200 + t) default)) = true := by decide

theorem v4s3_step_8200 : forall j : Nat, 8200 <= j -> j < 8400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8200 200 v4s3_chunk_8200

theorem v4s3_chain_8200 : forall j : Nat, j < 8400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8200 8400 (Nat.le_add_right 8200 200) v4s3_chain_8000 v4s3_step_8200

theorem v4s3_chunk_8400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (8400 + t) default)) = true := by decide

theorem v4s3_step_8400 : forall j : Nat, 8400 <= j -> j < 8600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8400 200 v4s3_chunk_8400

theorem v4s3_chain_8400 : forall j : Nat, j < 8600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8400 8600 (Nat.le_add_right 8400 200) v4s3_chain_8200 v4s3_step_8400

theorem v4s3_chunk_8600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (8600 + t) default)) = true := by decide

theorem v4s3_step_8600 : forall j : Nat, 8600 <= j -> j < 8800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8600 200 v4s3_chunk_8600

theorem v4s3_chain_8600 : forall j : Nat, j < 8800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8600 8800 (Nat.le_add_right 8600 200) v4s3_chain_8400 v4s3_step_8600

theorem v4s3_chunk_8800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (8800 + t) default)) = true := by decide

theorem v4s3_step_8800 : forall j : Nat, 8800 <= j -> j < 9000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8800 200 v4s3_chunk_8800

theorem v4s3_chain_8800 : forall j : Nat, j < 9000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8800 9000 (Nat.le_add_right 8800 200) v4s3_chain_8600 v4s3_step_8800

theorem v4s3_chunk_9000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (9000 + t) default)) = true := by decide

theorem v4s3_step_9000 : forall j : Nat, 9000 <= j -> j < 9200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9000 200 v4s3_chunk_9000

theorem v4s3_chain_9000 : forall j : Nat, j < 9200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9000 9200 (Nat.le_add_right 9000 200) v4s3_chain_8800 v4s3_step_9000

theorem v4s3_chunk_9200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (9200 + t) default)) = true := by decide

theorem v4s3_step_9200 : forall j : Nat, 9200 <= j -> j < 9400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9200 200 v4s3_chunk_9200

theorem v4s3_chain_9200 : forall j : Nat, j < 9400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9200 9400 (Nat.le_add_right 9200 200) v4s3_chain_9000 v4s3_step_9200

theorem v4s3_chunk_9400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (9400 + t) default)) = true := by decide

theorem v4s3_step_9400 : forall j : Nat, 9400 <= j -> j < 9600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9400 200 v4s3_chunk_9400

theorem v4s3_chain_9400 : forall j : Nat, j < 9600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9400 9600 (Nat.le_add_right 9400 200) v4s3_chain_9200 v4s3_step_9400

theorem v4s3_chunk_9600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (9600 + t) default)) = true := by decide

theorem v4s3_step_9600 : forall j : Nat, 9600 <= j -> j < 9800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9600 200 v4s3_chunk_9600

theorem v4s3_chain_9600 : forall j : Nat, j < 9800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9600 9800 (Nat.le_add_right 9600 200) v4s3_chain_9400 v4s3_step_9600

theorem v4s3_chunk_9800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (9800 + t) default)) = true := by decide

theorem v4s3_step_9800 : forall j : Nat, 9800 <= j -> j < 10000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9800 200 v4s3_chunk_9800

theorem v4s3_chain_9800 : forall j : Nat, j < 10000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9800 10000 (Nat.le_add_right 9800 200) v4s3_chain_9600 v4s3_step_9800

theorem v4s3_chunk_10000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (10000 + t) default)) = true := by decide

theorem v4s3_step_10000 : forall j : Nat, 10000 <= j -> j < 10200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10000 200 v4s3_chunk_10000

theorem v4s3_chain_10000 : forall j : Nat, j < 10200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10000 10200 (Nat.le_add_right 10000 200) v4s3_chain_9800 v4s3_step_10000

theorem v4s3_chunk_10200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (10200 + t) default)) = true := by decide

theorem v4s3_step_10200 : forall j : Nat, 10200 <= j -> j < 10400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10200 200 v4s3_chunk_10200

theorem v4s3_chain_10200 : forall j : Nat, j < 10400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10200 10400 (Nat.le_add_right 10200 200) v4s3_chain_10000 v4s3_step_10200

theorem v4s3_chunk_10400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (10400 + t) default)) = true := by decide

theorem v4s3_step_10400 : forall j : Nat, 10400 <= j -> j < 10600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10400 200 v4s3_chunk_10400

theorem v4s3_chain_10400 : forall j : Nat, j < 10600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10400 10600 (Nat.le_add_right 10400 200) v4s3_chain_10200 v4s3_step_10400

theorem v4s3_chunk_10600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (10600 + t) default)) = true := by decide

theorem v4s3_step_10600 : forall j : Nat, 10600 <= j -> j < 10800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10600 200 v4s3_chunk_10600

theorem v4s3_chain_10600 : forall j : Nat, j < 10800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10600 10800 (Nat.le_add_right 10600 200) v4s3_chain_10400 v4s3_step_10600

theorem v4s3_chunk_10800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (10800 + t) default)) = true := by decide

theorem v4s3_step_10800 : forall j : Nat, 10800 <= j -> j < 11000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10800 200 v4s3_chunk_10800

theorem v4s3_chain_10800 : forall j : Nat, j < 11000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10800 11000 (Nat.le_add_right 10800 200) v4s3_chain_10600 v4s3_step_10800

theorem v4s3_chunk_11000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (11000 + t) default)) = true := by decide

theorem v4s3_step_11000 : forall j : Nat, 11000 <= j -> j < 11200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11000 200 v4s3_chunk_11000

theorem v4s3_chain_11000 : forall j : Nat, j < 11200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11000 11200 (Nat.le_add_right 11000 200) v4s3_chain_10800 v4s3_step_11000

theorem v4s3_chunk_11200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (11200 + t) default)) = true := by decide

theorem v4s3_step_11200 : forall j : Nat, 11200 <= j -> j < 11400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11200 200 v4s3_chunk_11200

theorem v4s3_chain_11200 : forall j : Nat, j < 11400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11200 11400 (Nat.le_add_right 11200 200) v4s3_chain_11000 v4s3_step_11200

theorem v4s3_chunk_11400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (11400 + t) default)) = true := by decide

theorem v4s3_step_11400 : forall j : Nat, 11400 <= j -> j < 11600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11400 200 v4s3_chunk_11400

theorem v4s3_chain_11400 : forall j : Nat, j < 11600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11400 11600 (Nat.le_add_right 11400 200) v4s3_chain_11200 v4s3_step_11400

theorem v4s3_chunk_11600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (11600 + t) default)) = true := by decide

theorem v4s3_step_11600 : forall j : Nat, 11600 <= j -> j < 11800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11600 200 v4s3_chunk_11600

theorem v4s3_chain_11600 : forall j : Nat, j < 11800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11600 11800 (Nat.le_add_right 11600 200) v4s3_chain_11400 v4s3_step_11600

theorem v4s3_chunk_11800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (11800 + t) default)) = true := by decide

theorem v4s3_step_11800 : forall j : Nat, 11800 <= j -> j < 12000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11800 200 v4s3_chunk_11800

theorem v4s3_chain_11800 : forall j : Nat, j < 12000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11800 12000 (Nat.le_add_right 11800 200) v4s3_chain_11600 v4s3_step_11800

theorem v4s3_chunk_12000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (12000 + t) default)) = true := by decide

theorem v4s3_step_12000 : forall j : Nat, 12000 <= j -> j < 12200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12000 200 v4s3_chunk_12000

theorem v4s3_chain_12000 : forall j : Nat, j < 12200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12000 12200 (Nat.le_add_right 12000 200) v4s3_chain_11800 v4s3_step_12000

theorem v4s3_chunk_12200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (12200 + t) default)) = true := by decide

theorem v4s3_step_12200 : forall j : Nat, 12200 <= j -> j < 12400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12200 200 v4s3_chunk_12200

theorem v4s3_chain_12200 : forall j : Nat, j < 12400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12200 12400 (Nat.le_add_right 12200 200) v4s3_chain_12000 v4s3_step_12200

theorem v4s3_chunk_12400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (12400 + t) default)) = true := by decide

theorem v4s3_step_12400 : forall j : Nat, 12400 <= j -> j < 12600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12400 200 v4s3_chunk_12400

theorem v4s3_chain_12400 : forall j : Nat, j < 12600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12400 12600 (Nat.le_add_right 12400 200) v4s3_chain_12200 v4s3_step_12400

theorem v4s3_chunk_12600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (12600 + t) default)) = true := by decide

theorem v4s3_step_12600 : forall j : Nat, 12600 <= j -> j < 12800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12600 200 v4s3_chunk_12600

theorem v4s3_chain_12600 : forall j : Nat, j < 12800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12600 12800 (Nat.le_add_right 12600 200) v4s3_chain_12400 v4s3_step_12600

theorem v4s3_chunk_12800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (12800 + t) default)) = true := by decide

theorem v4s3_step_12800 : forall j : Nat, 12800 <= j -> j < 13000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12800 200 v4s3_chunk_12800

theorem v4s3_chain_12800 : forall j : Nat, j < 13000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12800 13000 (Nat.le_add_right 12800 200) v4s3_chain_12600 v4s3_step_12800

theorem v4s3_chunk_13000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (13000 + t) default)) = true := by decide

theorem v4s3_step_13000 : forall j : Nat, 13000 <= j -> j < 13200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13000 200 v4s3_chunk_13000

theorem v4s3_chain_13000 : forall j : Nat, j < 13200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13000 13200 (Nat.le_add_right 13000 200) v4s3_chain_12800 v4s3_step_13000

theorem v4s3_chunk_13200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (13200 + t) default)) = true := by decide

theorem v4s3_step_13200 : forall j : Nat, 13200 <= j -> j < 13400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13200 200 v4s3_chunk_13200

theorem v4s3_chain_13200 : forall j : Nat, j < 13400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13200 13400 (Nat.le_add_right 13200 200) v4s3_chain_13000 v4s3_step_13200

theorem v4s3_chunk_13400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (13400 + t) default)) = true := by decide

theorem v4s3_step_13400 : forall j : Nat, 13400 <= j -> j < 13600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13400 200 v4s3_chunk_13400

theorem v4s3_chain_13400 : forall j : Nat, j < 13600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13400 13600 (Nat.le_add_right 13400 200) v4s3_chain_13200 v4s3_step_13400

theorem v4s3_chunk_13600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (13600 + t) default)) = true := by decide

theorem v4s3_step_13600 : forall j : Nat, 13600 <= j -> j < 13800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13600 200 v4s3_chunk_13600

theorem v4s3_chain_13600 : forall j : Nat, j < 13800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13600 13800 (Nat.le_add_right 13600 200) v4s3_chain_13400 v4s3_step_13600

theorem v4s3_chunk_13800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (13800 + t) default)) = true := by decide

theorem v4s3_step_13800 : forall j : Nat, 13800 <= j -> j < 14000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13800 200 v4s3_chunk_13800

theorem v4s3_chain_13800 : forall j : Nat, j < 14000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13800 14000 (Nat.le_add_right 13800 200) v4s3_chain_13600 v4s3_step_13800

theorem v4s3_chunk_14000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (14000 + t) default)) = true := by decide

theorem v4s3_step_14000 : forall j : Nat, 14000 <= j -> j < 14200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14000 200 v4s3_chunk_14000

theorem v4s3_chain_14000 : forall j : Nat, j < 14200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14000 14200 (Nat.le_add_right 14000 200) v4s3_chain_13800 v4s3_step_14000

theorem v4s3_chunk_14200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (14200 + t) default)) = true := by decide

theorem v4s3_step_14200 : forall j : Nat, 14200 <= j -> j < 14400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14200 200 v4s3_chunk_14200

theorem v4s3_chain_14200 : forall j : Nat, j < 14400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14200 14400 (Nat.le_add_right 14200 200) v4s3_chain_14000 v4s3_step_14200

theorem v4s3_chunk_14400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (14400 + t) default)) = true := by decide

theorem v4s3_step_14400 : forall j : Nat, 14400 <= j -> j < 14600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14400 200 v4s3_chunk_14400

theorem v4s3_chain_14400 : forall j : Nat, j < 14600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14400 14600 (Nat.le_add_right 14400 200) v4s3_chain_14200 v4s3_step_14400

theorem v4s3_chunk_14600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (14600 + t) default)) = true := by decide

theorem v4s3_step_14600 : forall j : Nat, 14600 <= j -> j < 14800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14600 200 v4s3_chunk_14600

theorem v4s3_chain_14600 : forall j : Nat, j < 14800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14600 14800 (Nat.le_add_right 14600 200) v4s3_chain_14400 v4s3_step_14600

theorem v4s3_chunk_14800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (14800 + t) default)) = true := by decide

theorem v4s3_step_14800 : forall j : Nat, 14800 <= j -> j < 15000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14800 200 v4s3_chunk_14800

theorem v4s3_chain_14800 : forall j : Nat, j < 15000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14800 15000 (Nat.le_add_right 14800 200) v4s3_chain_14600 v4s3_step_14800

theorem v4s3_chunk_15000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (15000 + t) default)) = true := by decide

theorem v4s3_step_15000 : forall j : Nat, 15000 <= j -> j < 15200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15000 200 v4s3_chunk_15000

theorem v4s3_chain_15000 : forall j : Nat, j < 15200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15000 15200 (Nat.le_add_right 15000 200) v4s3_chain_14800 v4s3_step_15000

theorem v4s3_chunk_15200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (15200 + t) default)) = true := by decide

theorem v4s3_step_15200 : forall j : Nat, 15200 <= j -> j < 15400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15200 200 v4s3_chunk_15200

theorem v4s3_chain_15200 : forall j : Nat, j < 15400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15200 15400 (Nat.le_add_right 15200 200) v4s3_chain_15000 v4s3_step_15200

theorem v4s3_chunk_15400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (15400 + t) default)) = true := by decide

theorem v4s3_step_15400 : forall j : Nat, 15400 <= j -> j < 15600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15400 200 v4s3_chunk_15400

theorem v4s3_chain_15400 : forall j : Nat, j < 15600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15400 15600 (Nat.le_add_right 15400 200) v4s3_chain_15200 v4s3_step_15400

theorem v4s3_chunk_15600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (15600 + t) default)) = true := by decide

theorem v4s3_step_15600 : forall j : Nat, 15600 <= j -> j < 15800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15600 200 v4s3_chunk_15600

theorem v4s3_chain_15600 : forall j : Nat, j < 15800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15600 15800 (Nat.le_add_right 15600 200) v4s3_chain_15400 v4s3_step_15600

theorem v4s3_chunk_15800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (15800 + t) default)) = true := by decide

theorem v4s3_step_15800 : forall j : Nat, 15800 <= j -> j < 16000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15800 200 v4s3_chunk_15800

theorem v4s3_chain_15800 : forall j : Nat, j < 16000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15800 16000 (Nat.le_add_right 15800 200) v4s3_chain_15600 v4s3_step_15800

theorem v4s3_chunk_16000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (16000 + t) default)) = true := by decide

theorem v4s3_step_16000 : forall j : Nat, 16000 <= j -> j < 16200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16000 200 v4s3_chunk_16000

theorem v4s3_chain_16000 : forall j : Nat, j < 16200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16000 16200 (Nat.le_add_right 16000 200) v4s3_chain_15800 v4s3_step_16000

theorem v4s3_chunk_16200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (16200 + t) default)) = true := by decide

theorem v4s3_step_16200 : forall j : Nat, 16200 <= j -> j < 16400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16200 200 v4s3_chunk_16200

theorem v4s3_chain_16200 : forall j : Nat, j < 16400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16200 16400 (Nat.le_add_right 16200 200) v4s3_chain_16000 v4s3_step_16200

theorem v4s3_chunk_16400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (16400 + t) default)) = true := by decide

theorem v4s3_step_16400 : forall j : Nat, 16400 <= j -> j < 16600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16400 200 v4s3_chunk_16400

theorem v4s3_chain_16400 : forall j : Nat, j < 16600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16400 16600 (Nat.le_add_right 16400 200) v4s3_chain_16200 v4s3_step_16400

theorem v4s3_chunk_16600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (16600 + t) default)) = true := by decide

theorem v4s3_step_16600 : forall j : Nat, 16600 <= j -> j < 16800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16600 200 v4s3_chunk_16600

theorem v4s3_chain_16600 : forall j : Nat, j < 16800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16600 16800 (Nat.le_add_right 16600 200) v4s3_chain_16400 v4s3_step_16600

theorem v4s3_chunk_16800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (16800 + t) default)) = true := by decide

theorem v4s3_step_16800 : forall j : Nat, 16800 <= j -> j < 17000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16800 200 v4s3_chunk_16800

theorem v4s3_chain_16800 : forall j : Nat, j < 17000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16800 17000 (Nat.le_add_right 16800 200) v4s3_chain_16600 v4s3_step_16800

theorem v4s3_chunk_17000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (17000 + t) default)) = true := by decide

theorem v4s3_step_17000 : forall j : Nat, 17000 <= j -> j < 17200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17000 200 v4s3_chunk_17000

theorem v4s3_chain_17000 : forall j : Nat, j < 17200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17000 17200 (Nat.le_add_right 17000 200) v4s3_chain_16800 v4s3_step_17000

theorem v4s3_chunk_17200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (17200 + t) default)) = true := by decide

theorem v4s3_step_17200 : forall j : Nat, 17200 <= j -> j < 17400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17200 200 v4s3_chunk_17200

theorem v4s3_chain_17200 : forall j : Nat, j < 17400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17200 17400 (Nat.le_add_right 17200 200) v4s3_chain_17000 v4s3_step_17200

theorem v4s3_chunk_17400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (17400 + t) default)) = true := by decide

theorem v4s3_step_17400 : forall j : Nat, 17400 <= j -> j < 17600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17400 200 v4s3_chunk_17400

theorem v4s3_chain_17400 : forall j : Nat, j < 17600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17400 17600 (Nat.le_add_right 17400 200) v4s3_chain_17200 v4s3_step_17400

theorem v4s3_chunk_17600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (17600 + t) default)) = true := by decide

theorem v4s3_step_17600 : forall j : Nat, 17600 <= j -> j < 17800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17600 200 v4s3_chunk_17600

theorem v4s3_chain_17600 : forall j : Nat, j < 17800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17600 17800 (Nat.le_add_right 17600 200) v4s3_chain_17400 v4s3_step_17600

theorem v4s3_chunk_17800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (17800 + t) default)) = true := by decide

theorem v4s3_step_17800 : forall j : Nat, 17800 <= j -> j < 18000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17800 200 v4s3_chunk_17800

theorem v4s3_chain_17800 : forall j : Nat, j < 18000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17800 18000 (Nat.le_add_right 17800 200) v4s3_chain_17600 v4s3_step_17800

theorem v4s3_chunk_18000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (18000 + t) default)) = true := by decide

theorem v4s3_step_18000 : forall j : Nat, 18000 <= j -> j < 18200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18000 200 v4s3_chunk_18000

theorem v4s3_chain_18000 : forall j : Nat, j < 18200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18000 18200 (Nat.le_add_right 18000 200) v4s3_chain_17800 v4s3_step_18000

theorem v4s3_chunk_18200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (18200 + t) default)) = true := by decide

theorem v4s3_step_18200 : forall j : Nat, 18200 <= j -> j < 18400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18200 200 v4s3_chunk_18200

theorem v4s3_chain_18200 : forall j : Nat, j < 18400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18200 18400 (Nat.le_add_right 18200 200) v4s3_chain_18000 v4s3_step_18200

theorem v4s3_chunk_18400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (18400 + t) default)) = true := by decide

theorem v4s3_step_18400 : forall j : Nat, 18400 <= j -> j < 18600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18400 200 v4s3_chunk_18400

theorem v4s3_chain_18400 : forall j : Nat, j < 18600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18400 18600 (Nat.le_add_right 18400 200) v4s3_chain_18200 v4s3_step_18400

theorem v4s3_chunk_18600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (18600 + t) default)) = true := by decide

theorem v4s3_step_18600 : forall j : Nat, 18600 <= j -> j < 18800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18600 200 v4s3_chunk_18600

theorem v4s3_chain_18600 : forall j : Nat, j < 18800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18600 18800 (Nat.le_add_right 18600 200) v4s3_chain_18400 v4s3_step_18600

theorem v4s3_chunk_18800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (18800 + t) default)) = true := by decide

theorem v4s3_step_18800 : forall j : Nat, 18800 <= j -> j < 19000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18800 200 v4s3_chunk_18800

theorem v4s3_chain_18800 : forall j : Nat, j < 19000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18800 19000 (Nat.le_add_right 18800 200) v4s3_chain_18600 v4s3_step_18800

theorem v4s3_chunk_19000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (19000 + t) default)) = true := by decide

theorem v4s3_step_19000 : forall j : Nat, 19000 <= j -> j < 19200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19000 200 v4s3_chunk_19000

theorem v4s3_chain_19000 : forall j : Nat, j < 19200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19000 19200 (Nat.le_add_right 19000 200) v4s3_chain_18800 v4s3_step_19000

theorem v4s3_chunk_19200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (19200 + t) default)) = true := by decide

theorem v4s3_step_19200 : forall j : Nat, 19200 <= j -> j < 19400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19200 200 v4s3_chunk_19200

theorem v4s3_chain_19200 : forall j : Nat, j < 19400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19200 19400 (Nat.le_add_right 19200 200) v4s3_chain_19000 v4s3_step_19200

theorem v4s3_chunk_19400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (19400 + t) default)) = true := by decide

theorem v4s3_step_19400 : forall j : Nat, 19400 <= j -> j < 19600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19400 200 v4s3_chunk_19400

theorem v4s3_chain_19400 : forall j : Nat, j < 19600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19400 19600 (Nat.le_add_right 19400 200) v4s3_chain_19200 v4s3_step_19400

theorem v4s3_chunk_19600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (19600 + t) default)) = true := by decide

theorem v4s3_step_19600 : forall j : Nat, 19600 <= j -> j < 19800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19600 200 v4s3_chunk_19600

theorem v4s3_chain_19600 : forall j : Nat, j < 19800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19600 19800 (Nat.le_add_right 19600 200) v4s3_chain_19400 v4s3_step_19600

theorem v4s3_chunk_19800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (19800 + t) default)) = true := by decide

theorem v4s3_step_19800 : forall j : Nat, 19800 <= j -> j < 20000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19800 200 v4s3_chunk_19800

theorem v4s3_chain_19800 : forall j : Nat, j < 20000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19800 20000 (Nat.le_add_right 19800 200) v4s3_chain_19600 v4s3_step_19800

theorem v4s3_chunk_20000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (20000 + t) default)) = true := by decide

theorem v4s3_step_20000 : forall j : Nat, 20000 <= j -> j < 20200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20000 200 v4s3_chunk_20000

theorem v4s3_chain_20000 : forall j : Nat, j < 20200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20000 20200 (Nat.le_add_right 20000 200) v4s3_chain_19800 v4s3_step_20000

theorem v4s3_chunk_20200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (20200 + t) default)) = true := by decide

theorem v4s3_step_20200 : forall j : Nat, 20200 <= j -> j < 20400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20200 200 v4s3_chunk_20200

theorem v4s3_chain_20200 : forall j : Nat, j < 20400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20200 20400 (Nat.le_add_right 20200 200) v4s3_chain_20000 v4s3_step_20200

theorem v4s3_chunk_20400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (20400 + t) default)) = true := by decide

theorem v4s3_step_20400 : forall j : Nat, 20400 <= j -> j < 20600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20400 200 v4s3_chunk_20400

theorem v4s3_chain_20400 : forall j : Nat, j < 20600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20400 20600 (Nat.le_add_right 20400 200) v4s3_chain_20200 v4s3_step_20400

theorem v4s3_chunk_20600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (20600 + t) default)) = true := by decide

theorem v4s3_step_20600 : forall j : Nat, 20600 <= j -> j < 20800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20600 200 v4s3_chunk_20600

theorem v4s3_chain_20600 : forall j : Nat, j < 20800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20600 20800 (Nat.le_add_right 20600 200) v4s3_chain_20400 v4s3_step_20600

theorem v4s3_chunk_20800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (20800 + t) default)) = true := by decide

theorem v4s3_step_20800 : forall j : Nat, 20800 <= j -> j < 21000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20800 200 v4s3_chunk_20800

theorem v4s3_chain_20800 : forall j : Nat, j < 21000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20800 21000 (Nat.le_add_right 20800 200) v4s3_chain_20600 v4s3_step_20800

theorem v4s3_chunk_21000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (21000 + t) default)) = true := by decide

theorem v4s3_step_21000 : forall j : Nat, 21000 <= j -> j < 21200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21000 200 v4s3_chunk_21000

theorem v4s3_chain_21000 : forall j : Nat, j < 21200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21000 21200 (Nat.le_add_right 21000 200) v4s3_chain_20800 v4s3_step_21000

theorem v4s3_chunk_21200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (21200 + t) default)) = true := by decide

theorem v4s3_step_21200 : forall j : Nat, 21200 <= j -> j < 21400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21200 200 v4s3_chunk_21200

theorem v4s3_chain_21200 : forall j : Nat, j < 21400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21200 21400 (Nat.le_add_right 21200 200) v4s3_chain_21000 v4s3_step_21200

theorem v4s3_chunk_21400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (21400 + t) default)) = true := by decide

theorem v4s3_step_21400 : forall j : Nat, 21400 <= j -> j < 21600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21400 200 v4s3_chunk_21400

theorem v4s3_chain_21400 : forall j : Nat, j < 21600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21400 21600 (Nat.le_add_right 21400 200) v4s3_chain_21200 v4s3_step_21400

theorem v4s3_chunk_21600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (21600 + t) default)) = true := by decide

theorem v4s3_step_21600 : forall j : Nat, 21600 <= j -> j < 21800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21600 200 v4s3_chunk_21600

theorem v4s3_chain_21600 : forall j : Nat, j < 21800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21600 21800 (Nat.le_add_right 21600 200) v4s3_chain_21400 v4s3_step_21600

theorem v4s3_chunk_21800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (21800 + t) default)) = true := by decide

theorem v4s3_step_21800 : forall j : Nat, 21800 <= j -> j < 22000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21800 200 v4s3_chunk_21800

theorem v4s3_chain_21800 : forall j : Nat, j < 22000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21800 22000 (Nat.le_add_right 21800 200) v4s3_chain_21600 v4s3_step_21800

theorem v4s3_chunk_22000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (22000 + t) default)) = true := by decide

theorem v4s3_step_22000 : forall j : Nat, 22000 <= j -> j < 22200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22000 200 v4s3_chunk_22000

theorem v4s3_chain_22000 : forall j : Nat, j < 22200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22000 22200 (Nat.le_add_right 22000 200) v4s3_chain_21800 v4s3_step_22000

theorem v4s3_chunk_22200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (22200 + t) default)) = true := by decide

theorem v4s3_step_22200 : forall j : Nat, 22200 <= j -> j < 22400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22200 200 v4s3_chunk_22200

theorem v4s3_chain_22200 : forall j : Nat, j < 22400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22200 22400 (Nat.le_add_right 22200 200) v4s3_chain_22000 v4s3_step_22200

theorem v4s3_chunk_22400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (22400 + t) default)) = true := by decide

theorem v4s3_step_22400 : forall j : Nat, 22400 <= j -> j < 22600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22400 200 v4s3_chunk_22400

theorem v4s3_chain_22400 : forall j : Nat, j < 22600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22400 22600 (Nat.le_add_right 22400 200) v4s3_chain_22200 v4s3_step_22400

theorem v4s3_chunk_22600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (22600 + t) default)) = true := by decide

theorem v4s3_step_22600 : forall j : Nat, 22600 <= j -> j < 22800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22600 200 v4s3_chunk_22600

theorem v4s3_chain_22600 : forall j : Nat, j < 22800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22600 22800 (Nat.le_add_right 22600 200) v4s3_chain_22400 v4s3_step_22600

theorem v4s3_chunk_22800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (22800 + t) default)) = true := by decide

theorem v4s3_step_22800 : forall j : Nat, 22800 <= j -> j < 23000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22800 200 v4s3_chunk_22800

theorem v4s3_chain_22800 : forall j : Nat, j < 23000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22800 23000 (Nat.le_add_right 22800 200) v4s3_chain_22600 v4s3_step_22800

theorem v4s3_chunk_23000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (23000 + t) default)) = true := by decide

theorem v4s3_step_23000 : forall j : Nat, 23000 <= j -> j < 23200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23000 200 v4s3_chunk_23000

theorem v4s3_chain_23000 : forall j : Nat, j < 23200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23000 23200 (Nat.le_add_right 23000 200) v4s3_chain_22800 v4s3_step_23000

theorem v4s3_chunk_23200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (23200 + t) default)) = true := by decide

theorem v4s3_step_23200 : forall j : Nat, 23200 <= j -> j < 23400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23200 200 v4s3_chunk_23200

theorem v4s3_chain_23200 : forall j : Nat, j < 23400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23200 23400 (Nat.le_add_right 23200 200) v4s3_chain_23000 v4s3_step_23200

theorem v4s3_chunk_23400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (23400 + t) default)) = true := by decide

theorem v4s3_step_23400 : forall j : Nat, 23400 <= j -> j < 23600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23400 200 v4s3_chunk_23400

theorem v4s3_chain_23400 : forall j : Nat, j < 23600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23400 23600 (Nat.le_add_right 23400 200) v4s3_chain_23200 v4s3_step_23400

theorem v4s3_chunk_23600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (23600 + t) default)) = true := by decide

theorem v4s3_step_23600 : forall j : Nat, 23600 <= j -> j < 23800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23600 200 v4s3_chunk_23600

theorem v4s3_chain_23600 : forall j : Nat, j < 23800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23600 23800 (Nat.le_add_right 23600 200) v4s3_chain_23400 v4s3_step_23600

theorem v4s3_chunk_23800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (23800 + t) default)) = true := by decide

theorem v4s3_step_23800 : forall j : Nat, 23800 <= j -> j < 24000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23800 200 v4s3_chunk_23800

theorem v4s3_chain_23800 : forall j : Nat, j < 24000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23800 24000 (Nat.le_add_right 23800 200) v4s3_chain_23600 v4s3_step_23800

theorem v4s3_chunk_24000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24000 + t) default)) = true := by decide

theorem v4s3_step_24000 : forall j : Nat, 24000 <= j -> j < 24200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24000 200 v4s3_chunk_24000

theorem v4s3_chain_24000 : forall j : Nat, j < 24200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24000 24200 (Nat.le_add_right 24000 200) v4s3_chain_23800 v4s3_step_24000

theorem v4s3_chunk_24200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24200 + t) default)) = true := by decide

theorem v4s3_step_24200 : forall j : Nat, 24200 <= j -> j < 24400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24200 200 v4s3_chunk_24200

theorem v4s3_chain_24200 : forall j : Nat, j < 24400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24200 24400 (Nat.le_add_right 24200 200) v4s3_chain_24000 v4s3_step_24200

theorem v4s3_chunk_24400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24400 + t) default)) = true := by decide

theorem v4s3_step_24400 : forall j : Nat, 24400 <= j -> j < 24600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24400 200 v4s3_chunk_24400

theorem v4s3_chain_24400 : forall j : Nat, j < 24600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24400 24600 (Nat.le_add_right 24400 200) v4s3_chain_24200 v4s3_step_24400

theorem v4s3_chunk_24600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24600 + t) default)) = true := by decide

theorem v4s3_step_24600 : forall j : Nat, 24600 <= j -> j < 24800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24600 200 v4s3_chunk_24600

theorem v4s3_chain_24600 : forall j : Nat, j < 24800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24600 24800 (Nat.le_add_right 24600 200) v4s3_chain_24400 v4s3_step_24600

theorem v4s3_chunk_24800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24800 + t) default)) = true := by decide

theorem v4s3_step_24800 : forall j : Nat, 24800 <= j -> j < 25000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24800 200 v4s3_chunk_24800

theorem v4s3_chain_24800 : forall j : Nat, j < 25000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24800 25000 (Nat.le_add_right 24800 200) v4s3_chain_24600 v4s3_step_24800

theorem v4s3_chunk_25000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25000 + t) default)) = true := by decide

theorem v4s3_step_25000 : forall j : Nat, 25000 <= j -> j < 25200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25000 200 v4s3_chunk_25000

theorem v4s3_chain_25000 : forall j : Nat, j < 25200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25000 25200 (Nat.le_add_right 25000 200) v4s3_chain_24800 v4s3_step_25000

theorem v4s3_chunk_25200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25200 + t) default)) = true := by decide

theorem v4s3_step_25200 : forall j : Nat, 25200 <= j -> j < 25400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25200 200 v4s3_chunk_25200

theorem v4s3_chain_25200 : forall j : Nat, j < 25400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25200 25400 (Nat.le_add_right 25200 200) v4s3_chain_25000 v4s3_step_25200

theorem v4s3_chunk_25400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25400 + t) default)) = true := by decide

theorem v4s3_step_25400 : forall j : Nat, 25400 <= j -> j < 25600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25400 200 v4s3_chunk_25400

theorem v4s3_chain_25400 : forall j : Nat, j < 25600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25400 25600 (Nat.le_add_right 25400 200) v4s3_chain_25200 v4s3_step_25400

theorem v4s3_chunk_25600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25600 + t) default)) = true := by decide

theorem v4s3_step_25600 : forall j : Nat, 25600 <= j -> j < 25800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25600 200 v4s3_chunk_25600

theorem v4s3_chain_25600 : forall j : Nat, j < 25800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25600 25800 (Nat.le_add_right 25600 200) v4s3_chain_25400 v4s3_step_25600

theorem v4s3_chunk_25800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25800 + t) default)) = true := by decide

theorem v4s3_step_25800 : forall j : Nat, 25800 <= j -> j < 26000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25800 200 v4s3_chunk_25800

theorem v4s3_chain_25800 : forall j : Nat, j < 26000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25800 26000 (Nat.le_add_right 25800 200) v4s3_chain_25600 v4s3_step_25800

theorem v4s3_chunk_26000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26000 + t) default)) = true := by decide

theorem v4s3_step_26000 : forall j : Nat, 26000 <= j -> j < 26200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26000 200 v4s3_chunk_26000

theorem v4s3_chain_26000 : forall j : Nat, j < 26200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26000 26200 (Nat.le_add_right 26000 200) v4s3_chain_25800 v4s3_step_26000

theorem v4s3_chunk_26200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26200 + t) default)) = true := by decide

theorem v4s3_step_26200 : forall j : Nat, 26200 <= j -> j < 26400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26200 200 v4s3_chunk_26200

theorem v4s3_chain_26200 : forall j : Nat, j < 26400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26200 26400 (Nat.le_add_right 26200 200) v4s3_chain_26000 v4s3_step_26200

theorem v4s3_chunk_26400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26400 + t) default)) = true := by decide

theorem v4s3_step_26400 : forall j : Nat, 26400 <= j -> j < 26600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26400 200 v4s3_chunk_26400

theorem v4s3_chain_26400 : forall j : Nat, j < 26600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26400 26600 (Nat.le_add_right 26400 200) v4s3_chain_26200 v4s3_step_26400

theorem v4s3_chunk_26600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26600 + t) default)) = true := by decide

theorem v4s3_step_26600 : forall j : Nat, 26600 <= j -> j < 26800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26600 200 v4s3_chunk_26600

theorem v4s3_chain_26600 : forall j : Nat, j < 26800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26600 26800 (Nat.le_add_right 26600 200) v4s3_chain_26400 v4s3_step_26600

theorem v4s3_chunk_26800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26800 + t) default)) = true := by decide

theorem v4s3_step_26800 : forall j : Nat, 26800 <= j -> j < 27000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26800 200 v4s3_chunk_26800

theorem v4s3_chain_26800 : forall j : Nat, j < 27000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26800 27000 (Nat.le_add_right 26800 200) v4s3_chain_26600 v4s3_step_26800

theorem v4s3_chunk_27000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27000 + t) default)) = true := by decide

theorem v4s3_step_27000 : forall j : Nat, 27000 <= j -> j < 27200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27000 200 v4s3_chunk_27000

theorem v4s3_chain_27000 : forall j : Nat, j < 27200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27000 27200 (Nat.le_add_right 27000 200) v4s3_chain_26800 v4s3_step_27000

theorem v4s3_chunk_27200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27200 + t) default)) = true := by decide

theorem v4s3_step_27200 : forall j : Nat, 27200 <= j -> j < 27400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27200 200 v4s3_chunk_27200

theorem v4s3_chain_27200 : forall j : Nat, j < 27400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27200 27400 (Nat.le_add_right 27200 200) v4s3_chain_27000 v4s3_step_27200

theorem v4s3_chunk_27400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27400 + t) default)) = true := by decide

theorem v4s3_step_27400 : forall j : Nat, 27400 <= j -> j < 27600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27400 200 v4s3_chunk_27400

theorem v4s3_chain_27400 : forall j : Nat, j < 27600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27400 27600 (Nat.le_add_right 27400 200) v4s3_chain_27200 v4s3_step_27400

theorem v4s3_chunk_27600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27600 + t) default)) = true := by decide

theorem v4s3_step_27600 : forall j : Nat, 27600 <= j -> j < 27800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27600 200 v4s3_chunk_27600

theorem v4s3_chain_27600 : forall j : Nat, j < 27800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27600 27800 (Nat.le_add_right 27600 200) v4s3_chain_27400 v4s3_step_27600

theorem v4s3_chunk_27800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27800 + t) default)) = true := by decide

theorem v4s3_step_27800 : forall j : Nat, 27800 <= j -> j < 28000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27800 200 v4s3_chunk_27800

theorem v4s3_chain_27800 : forall j : Nat, j < 28000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27800 28000 (Nat.le_add_right 27800 200) v4s3_chain_27600 v4s3_step_27800

theorem v4s3_chunk_28000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28000 + t) default)) = true := by decide

theorem v4s3_step_28000 : forall j : Nat, 28000 <= j -> j < 28200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28000 200 v4s3_chunk_28000

theorem v4s3_chain_28000 : forall j : Nat, j < 28200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28000 28200 (Nat.le_add_right 28000 200) v4s3_chain_27800 v4s3_step_28000

theorem v4s3_chunk_28200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28200 + t) default)) = true := by decide

theorem v4s3_step_28200 : forall j : Nat, 28200 <= j -> j < 28400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28200 200 v4s3_chunk_28200

theorem v4s3_chain_28200 : forall j : Nat, j < 28400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28200 28400 (Nat.le_add_right 28200 200) v4s3_chain_28000 v4s3_step_28200

theorem v4s3_chunk_28400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28400 + t) default)) = true := by decide

theorem v4s3_step_28400 : forall j : Nat, 28400 <= j -> j < 28600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28400 200 v4s3_chunk_28400

theorem v4s3_chain_28400 : forall j : Nat, j < 28600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28400 28600 (Nat.le_add_right 28400 200) v4s3_chain_28200 v4s3_step_28400

theorem v4s3_chunk_28600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28600 + t) default)) = true := by decide

theorem v4s3_step_28600 : forall j : Nat, 28600 <= j -> j < 28800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28600 200 v4s3_chunk_28600

theorem v4s3_chain_28600 : forall j : Nat, j < 28800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28600 28800 (Nat.le_add_right 28600 200) v4s3_chain_28400 v4s3_step_28600

theorem v4s3_chunk_28800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28800 + t) default)) = true := by decide

theorem v4s3_step_28800 : forall j : Nat, 28800 <= j -> j < 29000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28800 200 v4s3_chunk_28800

theorem v4s3_chain_28800 : forall j : Nat, j < 29000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28800 29000 (Nat.le_add_right 28800 200) v4s3_chain_28600 v4s3_step_28800

theorem v4s3_chunk_29000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29000 + t) default)) = true := by decide

theorem v4s3_step_29000 : forall j : Nat, 29000 <= j -> j < 29200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29000 200 v4s3_chunk_29000

theorem v4s3_chain_29000 : forall j : Nat, j < 29200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29000 29200 (Nat.le_add_right 29000 200) v4s3_chain_28800 v4s3_step_29000

theorem v4s3_chunk_29200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29200 + t) default)) = true := by decide

theorem v4s3_step_29200 : forall j : Nat, 29200 <= j -> j < 29400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29200 200 v4s3_chunk_29200

theorem v4s3_chain_29200 : forall j : Nat, j < 29400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29200 29400 (Nat.le_add_right 29200 200) v4s3_chain_29000 v4s3_step_29200

theorem v4s3_chunk_29400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29400 + t) default)) = true := by decide

theorem v4s3_step_29400 : forall j : Nat, 29400 <= j -> j < 29600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29400 200 v4s3_chunk_29400

theorem v4s3_chain_29400 : forall j : Nat, j < 29600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29400 29600 (Nat.le_add_right 29400 200) v4s3_chain_29200 v4s3_step_29400

theorem v4s3_chunk_29600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29600 + t) default)) = true := by decide

theorem v4s3_step_29600 : forall j : Nat, 29600 <= j -> j < 29800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29600 200 v4s3_chunk_29600

theorem v4s3_chain_29600 : forall j : Nat, j < 29800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29600 29800 (Nat.le_add_right 29600 200) v4s3_chain_29400 v4s3_step_29600

theorem v4s3_chunk_29800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29800 + t) default)) = true := by decide

theorem v4s3_step_29800 : forall j : Nat, 29800 <= j -> j < 30000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29800 200 v4s3_chunk_29800

theorem v4s3_chain_29800 : forall j : Nat, j < 30000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29800 30000 (Nat.le_add_right 29800 200) v4s3_chain_29600 v4s3_step_29800

theorem v4s3_chunk_30000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30000 + t) default)) = true := by decide

theorem v4s3_step_30000 : forall j : Nat, 30000 <= j -> j < 30200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30000 200 v4s3_chunk_30000

theorem v4s3_chain_30000 : forall j : Nat, j < 30200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30000 30200 (Nat.le_add_right 30000 200) v4s3_chain_29800 v4s3_step_30000

theorem v4s3_chunk_30200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30200 + t) default)) = true := by decide

theorem v4s3_step_30200 : forall j : Nat, 30200 <= j -> j < 30400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30200 200 v4s3_chunk_30200

theorem v4s3_chain_30200 : forall j : Nat, j < 30400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30200 30400 (Nat.le_add_right 30200 200) v4s3_chain_30000 v4s3_step_30200

theorem v4s3_chunk_30400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30400 + t) default)) = true := by decide

theorem v4s3_step_30400 : forall j : Nat, 30400 <= j -> j < 30600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30400 200 v4s3_chunk_30400

theorem v4s3_chain_30400 : forall j : Nat, j < 30600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30400 30600 (Nat.le_add_right 30400 200) v4s3_chain_30200 v4s3_step_30400

theorem v4s3_chunk_30600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30600 + t) default)) = true := by decide

theorem v4s3_step_30600 : forall j : Nat, 30600 <= j -> j < 30800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30600 200 v4s3_chunk_30600

theorem v4s3_chain_30600 : forall j : Nat, j < 30800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30600 30800 (Nat.le_add_right 30600 200) v4s3_chain_30400 v4s3_step_30600

theorem v4s3_chunk_30800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30800 + t) default)) = true := by decide

theorem v4s3_step_30800 : forall j : Nat, 30800 <= j -> j < 31000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30800 200 v4s3_chunk_30800

theorem v4s3_chain_30800 : forall j : Nat, j < 31000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30800 31000 (Nat.le_add_right 30800 200) v4s3_chain_30600 v4s3_step_30800

theorem v4s3_chunk_31000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31000 + t) default)) = true := by decide

theorem v4s3_step_31000 : forall j : Nat, 31000 <= j -> j < 31200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31000 200 v4s3_chunk_31000

theorem v4s3_chain_31000 : forall j : Nat, j < 31200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31000 31200 (Nat.le_add_right 31000 200) v4s3_chain_30800 v4s3_step_31000

theorem v4s3_chunk_31200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31200 + t) default)) = true := by decide

theorem v4s3_step_31200 : forall j : Nat, 31200 <= j -> j < 31400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31200 200 v4s3_chunk_31200

theorem v4s3_chain_31200 : forall j : Nat, j < 31400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31200 31400 (Nat.le_add_right 31200 200) v4s3_chain_31000 v4s3_step_31200

theorem v4s3_chunk_31400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31400 + t) default)) = true := by decide

theorem v4s3_step_31400 : forall j : Nat, 31400 <= j -> j < 31600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31400 200 v4s3_chunk_31400

theorem v4s3_chain_31400 : forall j : Nat, j < 31600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31400 31600 (Nat.le_add_right 31400 200) v4s3_chain_31200 v4s3_step_31400

theorem v4s3_chunk_31600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31600 + t) default)) = true := by decide

theorem v4s3_step_31600 : forall j : Nat, 31600 <= j -> j < 31800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31600 200 v4s3_chunk_31600

theorem v4s3_chain_31600 : forall j : Nat, j < 31800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31600 31800 (Nat.le_add_right 31600 200) v4s3_chain_31400 v4s3_step_31600

theorem v4s3_chunk_31800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31800 + t) default)) = true := by decide

theorem v4s3_step_31800 : forall j : Nat, 31800 <= j -> j < 32000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31800 200 v4s3_chunk_31800

theorem v4s3_chain_31800 : forall j : Nat, j < 32000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31800 32000 (Nat.le_add_right 31800 200) v4s3_chain_31600 v4s3_step_31800

theorem v4s3_chunk_32000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (32000 + t) default)) = true := by decide

theorem v4s3_step_32000 : forall j : Nat, 32000 <= j -> j < 32200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32000 200 v4s3_chunk_32000

theorem v4s3_chain_32000 : forall j : Nat, j < 32200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32000 32200 (Nat.le_add_right 32000 200) v4s3_chain_31800 v4s3_step_32000

theorem v4s3_chunk_32200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (32200 + t) default)) = true := by decide

theorem v4s3_step_32200 : forall j : Nat, 32200 <= j -> j < 32400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32200 200 v4s3_chunk_32200

theorem v4s3_chain_32200 : forall j : Nat, j < 32400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32200 32400 (Nat.le_add_right 32200 200) v4s3_chain_32000 v4s3_step_32200

theorem v4s3_chunk_32400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (32400 + t) default)) = true := by decide

theorem v4s3_step_32400 : forall j : Nat, 32400 <= j -> j < 32600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32400 200 v4s3_chunk_32400

theorem v4s3_chain_32400 : forall j : Nat, j < 32600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32400 32600 (Nat.le_add_right 32400 200) v4s3_chain_32200 v4s3_step_32400

theorem v4s3_chunk_32600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (32600 + t) default)) = true := by decide

theorem v4s3_step_32600 : forall j : Nat, 32600 <= j -> j < 32800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32600 200 v4s3_chunk_32600

theorem v4s3_chain_32600 : forall j : Nat, j < 32800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32600 32800 (Nat.le_add_right 32600 200) v4s3_chain_32400 v4s3_step_32600

theorem v4s3_chunk_32800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (32800 + t) default)) = true := by decide

theorem v4s3_step_32800 : forall j : Nat, 32800 <= j -> j < 33000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32800 200 v4s3_chunk_32800

theorem v4s3_chain_32800 : forall j : Nat, j < 33000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32800 33000 (Nat.le_add_right 32800 200) v4s3_chain_32600 v4s3_step_32800

theorem v4s3_chunk_33000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (33000 + t) default)) = true := by decide

theorem v4s3_step_33000 : forall j : Nat, 33000 <= j -> j < 33200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33000 200 v4s3_chunk_33000

theorem v4s3_chain_33000 : forall j : Nat, j < 33200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33000 33200 (Nat.le_add_right 33000 200) v4s3_chain_32800 v4s3_step_33000

theorem v4s3_chunk_33200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (33200 + t) default)) = true := by decide

theorem v4s3_step_33200 : forall j : Nat, 33200 <= j -> j < 33400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33200 200 v4s3_chunk_33200

theorem v4s3_chain_33200 : forall j : Nat, j < 33400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33200 33400 (Nat.le_add_right 33200 200) v4s3_chain_33000 v4s3_step_33200

theorem v4s3_chunk_33400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (33400 + t) default)) = true := by decide

theorem v4s3_step_33400 : forall j : Nat, 33400 <= j -> j < 33600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33400 200 v4s3_chunk_33400

theorem v4s3_chain_33400 : forall j : Nat, j < 33600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33400 33600 (Nat.le_add_right 33400 200) v4s3_chain_33200 v4s3_step_33400

theorem v4s3_chunk_33600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (33600 + t) default)) = true := by decide

theorem v4s3_step_33600 : forall j : Nat, 33600 <= j -> j < 33800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33600 200 v4s3_chunk_33600

theorem v4s3_chain_33600 : forall j : Nat, j < 33800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33600 33800 (Nat.le_add_right 33600 200) v4s3_chain_33400 v4s3_step_33600

theorem v4s3_chunk_33800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (33800 + t) default)) = true := by decide

theorem v4s3_step_33800 : forall j : Nat, 33800 <= j -> j < 34000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33800 200 v4s3_chunk_33800

theorem v4s3_chain_33800 : forall j : Nat, j < 34000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33800 34000 (Nat.le_add_right 33800 200) v4s3_chain_33600 v4s3_step_33800

theorem v4s3_chunk_34000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (34000 + t) default)) = true := by decide

theorem v4s3_step_34000 : forall j : Nat, 34000 <= j -> j < 34200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34000 200 v4s3_chunk_34000

theorem v4s3_chain_34000 : forall j : Nat, j < 34200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34000 34200 (Nat.le_add_right 34000 200) v4s3_chain_33800 v4s3_step_34000

theorem v4s3_chunk_34200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (34200 + t) default)) = true := by decide

theorem v4s3_step_34200 : forall j : Nat, 34200 <= j -> j < 34400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34200 200 v4s3_chunk_34200

theorem v4s3_chain_34200 : forall j : Nat, j < 34400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34200 34400 (Nat.le_add_right 34200 200) v4s3_chain_34000 v4s3_step_34200

theorem v4s3_chunk_34400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (34400 + t) default)) = true := by decide

theorem v4s3_step_34400 : forall j : Nat, 34400 <= j -> j < 34600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34400 200 v4s3_chunk_34400

theorem v4s3_chain_34400 : forall j : Nat, j < 34600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34400 34600 (Nat.le_add_right 34400 200) v4s3_chain_34200 v4s3_step_34400

theorem v4s3_chunk_34600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (34600 + t) default)) = true := by decide

theorem v4s3_step_34600 : forall j : Nat, 34600 <= j -> j < 34800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34600 200 v4s3_chunk_34600

theorem v4s3_chain_34600 : forall j : Nat, j < 34800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34600 34800 (Nat.le_add_right 34600 200) v4s3_chain_34400 v4s3_step_34600

theorem v4s3_chunk_34800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (34800 + t) default)) = true := by decide

theorem v4s3_step_34800 : forall j : Nat, 34800 <= j -> j < 35000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34800 200 v4s3_chunk_34800

theorem v4s3_chain_34800 : forall j : Nat, j < 35000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34800 35000 (Nat.le_add_right 34800 200) v4s3_chain_34600 v4s3_step_34800

theorem v4s3_chunk_35000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (35000 + t) default)) = true := by decide

theorem v4s3_step_35000 : forall j : Nat, 35000 <= j -> j < 35200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35000 200 v4s3_chunk_35000

theorem v4s3_chain_35000 : forall j : Nat, j < 35200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35000 35200 (Nat.le_add_right 35000 200) v4s3_chain_34800 v4s3_step_35000

theorem v4s3_chunk_35200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (35200 + t) default)) = true := by decide

theorem v4s3_step_35200 : forall j : Nat, 35200 <= j -> j < 35400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35200 200 v4s3_chunk_35200

theorem v4s3_chain_35200 : forall j : Nat, j < 35400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35200 35400 (Nat.le_add_right 35200 200) v4s3_chain_35000 v4s3_step_35200

theorem v4s3_chunk_35400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (35400 + t) default)) = true := by decide

theorem v4s3_step_35400 : forall j : Nat, 35400 <= j -> j < 35600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35400 200 v4s3_chunk_35400

theorem v4s3_chain_35400 : forall j : Nat, j < 35600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35400 35600 (Nat.le_add_right 35400 200) v4s3_chain_35200 v4s3_step_35400

theorem v4s3_chunk_35600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (35600 + t) default)) = true := by decide

theorem v4s3_step_35600 : forall j : Nat, 35600 <= j -> j < 35800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35600 200 v4s3_chunk_35600

theorem v4s3_chain_35600 : forall j : Nat, j < 35800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35600 35800 (Nat.le_add_right 35600 200) v4s3_chain_35400 v4s3_step_35600

theorem v4s3_chunk_35800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (35800 + t) default)) = true := by decide

theorem v4s3_step_35800 : forall j : Nat, 35800 <= j -> j < 36000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35800 200 v4s3_chunk_35800

theorem v4s3_chain_35800 : forall j : Nat, j < 36000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35800 36000 (Nat.le_add_right 35800 200) v4s3_chain_35600 v4s3_step_35800

theorem v4s3_chunk_36000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (36000 + t) default)) = true := by decide

theorem v4s3_step_36000 : forall j : Nat, 36000 <= j -> j < 36200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36000 200 v4s3_chunk_36000

theorem v4s3_chain_36000 : forall j : Nat, j < 36200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36000 36200 (Nat.le_add_right 36000 200) v4s3_chain_35800 v4s3_step_36000

theorem v4s3_chunk_36200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (36200 + t) default)) = true := by decide

theorem v4s3_step_36200 : forall j : Nat, 36200 <= j -> j < 36400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36200 200 v4s3_chunk_36200

theorem v4s3_chain_36200 : forall j : Nat, j < 36400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36200 36400 (Nat.le_add_right 36200 200) v4s3_chain_36000 v4s3_step_36200

theorem v4s3_chunk_36400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (36400 + t) default)) = true := by decide

theorem v4s3_step_36400 : forall j : Nat, 36400 <= j -> j < 36600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36400 200 v4s3_chunk_36400

theorem v4s3_chain_36400 : forall j : Nat, j < 36600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36400 36600 (Nat.le_add_right 36400 200) v4s3_chain_36200 v4s3_step_36400

theorem v4s3_chunk_36600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (36600 + t) default)) = true := by decide

theorem v4s3_step_36600 : forall j : Nat, 36600 <= j -> j < 36800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36600 200 v4s3_chunk_36600

theorem v4s3_chain_36600 : forall j : Nat, j < 36800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36600 36800 (Nat.le_add_right 36600 200) v4s3_chain_36400 v4s3_step_36600

theorem v4s3_chunk_36800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (36800 + t) default)) = true := by decide

theorem v4s3_step_36800 : forall j : Nat, 36800 <= j -> j < 37000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36800 200 v4s3_chunk_36800

theorem v4s3_chain_36800 : forall j : Nat, j < 37000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36800 37000 (Nat.le_add_right 36800 200) v4s3_chain_36600 v4s3_step_36800

theorem v4s3_chunk_37000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (37000 + t) default)) = true := by decide

theorem v4s3_step_37000 : forall j : Nat, 37000 <= j -> j < 37200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37000 200 v4s3_chunk_37000

theorem v4s3_chain_37000 : forall j : Nat, j < 37200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37000 37200 (Nat.le_add_right 37000 200) v4s3_chain_36800 v4s3_step_37000

theorem v4s3_chunk_37200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (37200 + t) default)) = true := by decide

theorem v4s3_step_37200 : forall j : Nat, 37200 <= j -> j < 37400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37200 200 v4s3_chunk_37200

theorem v4s3_chain_37200 : forall j : Nat, j < 37400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37200 37400 (Nat.le_add_right 37200 200) v4s3_chain_37000 v4s3_step_37200

theorem v4s3_chunk_37400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (37400 + t) default)) = true := by decide

theorem v4s3_step_37400 : forall j : Nat, 37400 <= j -> j < 37600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37400 200 v4s3_chunk_37400

theorem v4s3_chain_37400 : forall j : Nat, j < 37600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37400 37600 (Nat.le_add_right 37400 200) v4s3_chain_37200 v4s3_step_37400

theorem v4s3_chunk_37600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (37600 + t) default)) = true := by decide

theorem v4s3_step_37600 : forall j : Nat, 37600 <= j -> j < 37800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37600 200 v4s3_chunk_37600

theorem v4s3_chain_37600 : forall j : Nat, j < 37800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37600 37800 (Nat.le_add_right 37600 200) v4s3_chain_37400 v4s3_step_37600

theorem v4s3_chunk_37800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (37800 + t) default)) = true := by decide

theorem v4s3_step_37800 : forall j : Nat, 37800 <= j -> j < 38000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37800 200 v4s3_chunk_37800

theorem v4s3_chain_37800 : forall j : Nat, j < 38000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37800 38000 (Nat.le_add_right 37800 200) v4s3_chain_37600 v4s3_step_37800

theorem v4s3_chunk_38000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (38000 + t) default)) = true := by decide

theorem v4s3_step_38000 : forall j : Nat, 38000 <= j -> j < 38200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38000 200 v4s3_chunk_38000

theorem v4s3_chain_38000 : forall j : Nat, j < 38200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38000 38200 (Nat.le_add_right 38000 200) v4s3_chain_37800 v4s3_step_38000

theorem v4s3_chunk_38200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (38200 + t) default)) = true := by decide

theorem v4s3_step_38200 : forall j : Nat, 38200 <= j -> j < 38400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38200 200 v4s3_chunk_38200

theorem v4s3_chain_38200 : forall j : Nat, j < 38400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38200 38400 (Nat.le_add_right 38200 200) v4s3_chain_38000 v4s3_step_38200

theorem v4s3_chunk_38400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (38400 + t) default)) = true := by decide

theorem v4s3_step_38400 : forall j : Nat, 38400 <= j -> j < 38600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38400 200 v4s3_chunk_38400

theorem v4s3_chain_38400 : forall j : Nat, j < 38600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38400 38600 (Nat.le_add_right 38400 200) v4s3_chain_38200 v4s3_step_38400

theorem v4s3_chunk_38600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (38600 + t) default)) = true := by decide

theorem v4s3_step_38600 : forall j : Nat, 38600 <= j -> j < 38800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38600 200 v4s3_chunk_38600

theorem v4s3_chain_38600 : forall j : Nat, j < 38800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38600 38800 (Nat.le_add_right 38600 200) v4s3_chain_38400 v4s3_step_38600

theorem v4s3_chunk_38800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (38800 + t) default)) = true := by decide

theorem v4s3_step_38800 : forall j : Nat, 38800 <= j -> j < 39000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38800 200 v4s3_chunk_38800

theorem v4s3_chain_38800 : forall j : Nat, j < 39000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38800 39000 (Nat.le_add_right 38800 200) v4s3_chain_38600 v4s3_step_38800

theorem v4s3_chunk_39000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (39000 + t) default)) = true := by decide

theorem v4s3_step_39000 : forall j : Nat, 39000 <= j -> j < 39200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39000 200 v4s3_chunk_39000

theorem v4s3_chain_39000 : forall j : Nat, j < 39200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39000 39200 (Nat.le_add_right 39000 200) v4s3_chain_38800 v4s3_step_39000

theorem v4s3_chunk_39200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (39200 + t) default)) = true := by decide

theorem v4s3_step_39200 : forall j : Nat, 39200 <= j -> j < 39400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39200 200 v4s3_chunk_39200

theorem v4s3_chain_39200 : forall j : Nat, j < 39400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39200 39400 (Nat.le_add_right 39200 200) v4s3_chain_39000 v4s3_step_39200

theorem v4s3_chunk_39400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (39400 + t) default)) = true := by decide

theorem v4s3_step_39400 : forall j : Nat, 39400 <= j -> j < 39600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39400 200 v4s3_chunk_39400

theorem v4s3_chain_39400 : forall j : Nat, j < 39600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39400 39600 (Nat.le_add_right 39400 200) v4s3_chain_39200 v4s3_step_39400

theorem v4s3_chunk_39600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (39600 + t) default)) = true := by decide

theorem v4s3_step_39600 : forall j : Nat, 39600 <= j -> j < 39800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39600 200 v4s3_chunk_39600

theorem v4s3_chain_39600 : forall j : Nat, j < 39800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39600 39800 (Nat.le_add_right 39600 200) v4s3_chain_39400 v4s3_step_39600

theorem v4s3_chunk_39800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (39800 + t) default)) = true := by decide

theorem v4s3_step_39800 : forall j : Nat, 39800 <= j -> j < 40000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39800 200 v4s3_chunk_39800

theorem v4s3_chain_39800 : forall j : Nat, j < 40000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39800 40000 (Nat.le_add_right 39800 200) v4s3_chain_39600 v4s3_step_39800

theorem v4s3_chunk_40000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40000 + t) default)) = true := by decide

theorem v4s3_step_40000 : forall j : Nat, 40000 <= j -> j < 40200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40000 200 v4s3_chunk_40000

theorem v4s3_chain_40000 : forall j : Nat, j < 40200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40000 40200 (Nat.le_add_right 40000 200) v4s3_chain_39800 v4s3_step_40000

theorem v4s3_chunk_40200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40200 + t) default)) = true := by decide

theorem v4s3_step_40200 : forall j : Nat, 40200 <= j -> j < 40400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40200 200 v4s3_chunk_40200

theorem v4s3_chain_40200 : forall j : Nat, j < 40400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40200 40400 (Nat.le_add_right 40200 200) v4s3_chain_40000 v4s3_step_40200

theorem v4s3_chunk_40400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40400 + t) default)) = true := by decide

theorem v4s3_step_40400 : forall j : Nat, 40400 <= j -> j < 40600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40400 200 v4s3_chunk_40400

theorem v4s3_chain_40400 : forall j : Nat, j < 40600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40400 40600 (Nat.le_add_right 40400 200) v4s3_chain_40200 v4s3_step_40400

theorem v4s3_chunk_40600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40600 + t) default)) = true := by decide

theorem v4s3_step_40600 : forall j : Nat, 40600 <= j -> j < 40800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40600 200 v4s3_chunk_40600

theorem v4s3_chain_40600 : forall j : Nat, j < 40800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40600 40800 (Nat.le_add_right 40600 200) v4s3_chain_40400 v4s3_step_40600

theorem v4s3_chunk_40800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40800 + t) default)) = true := by decide

theorem v4s3_step_40800 : forall j : Nat, 40800 <= j -> j < 41000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40800 200 v4s3_chunk_40800

theorem v4s3_chain_40800 : forall j : Nat, j < 41000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40800 41000 (Nat.le_add_right 40800 200) v4s3_chain_40600 v4s3_step_40800

theorem v4s3_chunk_41000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41000 + t) default)) = true := by decide

theorem v4s3_step_41000 : forall j : Nat, 41000 <= j -> j < 41200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41000 200 v4s3_chunk_41000

theorem v4s3_chain_41000 : forall j : Nat, j < 41200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41000 41200 (Nat.le_add_right 41000 200) v4s3_chain_40800 v4s3_step_41000

theorem v4s3_chunk_41200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41200 + t) default)) = true := by decide

theorem v4s3_step_41200 : forall j : Nat, 41200 <= j -> j < 41400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41200 200 v4s3_chunk_41200

theorem v4s3_chain_41200 : forall j : Nat, j < 41400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41200 41400 (Nat.le_add_right 41200 200) v4s3_chain_41000 v4s3_step_41200

theorem v4s3_chunk_41400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41400 + t) default)) = true := by decide

theorem v4s3_step_41400 : forall j : Nat, 41400 <= j -> j < 41600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41400 200 v4s3_chunk_41400

theorem v4s3_chain_41400 : forall j : Nat, j < 41600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41400 41600 (Nat.le_add_right 41400 200) v4s3_chain_41200 v4s3_step_41400

theorem v4s3_chunk_41600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41600 + t) default)) = true := by decide

theorem v4s3_step_41600 : forall j : Nat, 41600 <= j -> j < 41800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41600 200 v4s3_chunk_41600

theorem v4s3_chain_41600 : forall j : Nat, j < 41800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41600 41800 (Nat.le_add_right 41600 200) v4s3_chain_41400 v4s3_step_41600

theorem v4s3_chunk_41800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41800 + t) default)) = true := by decide

theorem v4s3_step_41800 : forall j : Nat, 41800 <= j -> j < 42000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41800 200 v4s3_chunk_41800

theorem v4s3_chain_41800 : forall j : Nat, j < 42000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41800 42000 (Nat.le_add_right 41800 200) v4s3_chain_41600 v4s3_step_41800

theorem v4s3_chunk_42000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42000 + t) default)) = true := by decide

theorem v4s3_step_42000 : forall j : Nat, 42000 <= j -> j < 42200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42000 200 v4s3_chunk_42000

theorem v4s3_chain_42000 : forall j : Nat, j < 42200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42000 42200 (Nat.le_add_right 42000 200) v4s3_chain_41800 v4s3_step_42000

theorem v4s3_chunk_42200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42200 + t) default)) = true := by decide

theorem v4s3_step_42200 : forall j : Nat, 42200 <= j -> j < 42400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42200 200 v4s3_chunk_42200

theorem v4s3_chain_42200 : forall j : Nat, j < 42400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42200 42400 (Nat.le_add_right 42200 200) v4s3_chain_42000 v4s3_step_42200

theorem v4s3_chunk_42400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42400 + t) default)) = true := by decide

theorem v4s3_step_42400 : forall j : Nat, 42400 <= j -> j < 42600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42400 200 v4s3_chunk_42400

theorem v4s3_chain_42400 : forall j : Nat, j < 42600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42400 42600 (Nat.le_add_right 42400 200) v4s3_chain_42200 v4s3_step_42400

theorem v4s3_chunk_42600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42600 + t) default)) = true := by decide

theorem v4s3_step_42600 : forall j : Nat, 42600 <= j -> j < 42800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42600 200 v4s3_chunk_42600

theorem v4s3_chain_42600 : forall j : Nat, j < 42800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42600 42800 (Nat.le_add_right 42600 200) v4s3_chain_42400 v4s3_step_42600

theorem v4s3_chunk_42800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42800 + t) default)) = true := by decide

theorem v4s3_step_42800 : forall j : Nat, 42800 <= j -> j < 43000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42800 200 v4s3_chunk_42800

theorem v4s3_chain_42800 : forall j : Nat, j < 43000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42800 43000 (Nat.le_add_right 42800 200) v4s3_chain_42600 v4s3_step_42800

theorem v4s3_chunk_43000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43000 + t) default)) = true := by decide

theorem v4s3_step_43000 : forall j : Nat, 43000 <= j -> j < 43200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43000 200 v4s3_chunk_43000

theorem v4s3_chain_43000 : forall j : Nat, j < 43200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43000 43200 (Nat.le_add_right 43000 200) v4s3_chain_42800 v4s3_step_43000

theorem v4s3_chunk_43200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43200 + t) default)) = true := by decide

theorem v4s3_step_43200 : forall j : Nat, 43200 <= j -> j < 43400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43200 200 v4s3_chunk_43200

theorem v4s3_chain_43200 : forall j : Nat, j < 43400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43200 43400 (Nat.le_add_right 43200 200) v4s3_chain_43000 v4s3_step_43200

theorem v4s3_chunk_43400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43400 + t) default)) = true := by decide

theorem v4s3_step_43400 : forall j : Nat, 43400 <= j -> j < 43600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43400 200 v4s3_chunk_43400

theorem v4s3_chain_43400 : forall j : Nat, j < 43600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43400 43600 (Nat.le_add_right 43400 200) v4s3_chain_43200 v4s3_step_43400

theorem v4s3_chunk_43600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43600 + t) default)) = true := by decide

theorem v4s3_step_43600 : forall j : Nat, 43600 <= j -> j < 43800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43600 200 v4s3_chunk_43600

theorem v4s3_chain_43600 : forall j : Nat, j < 43800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43600 43800 (Nat.le_add_right 43600 200) v4s3_chain_43400 v4s3_step_43600

theorem v4s3_chunk_43800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43800 + t) default)) = true := by decide

theorem v4s3_step_43800 : forall j : Nat, 43800 <= j -> j < 44000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43800 200 v4s3_chunk_43800

theorem v4s3_chain_43800 : forall j : Nat, j < 44000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43800 44000 (Nat.le_add_right 43800 200) v4s3_chain_43600 v4s3_step_43800

theorem v4s3_chunk_44000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44000 + t) default)) = true := by decide

theorem v4s3_step_44000 : forall j : Nat, 44000 <= j -> j < 44200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44000 200 v4s3_chunk_44000

theorem v4s3_chain_44000 : forall j : Nat, j < 44200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44000 44200 (Nat.le_add_right 44000 200) v4s3_chain_43800 v4s3_step_44000

theorem v4s3_chunk_44200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44200 + t) default)) = true := by decide

theorem v4s3_step_44200 : forall j : Nat, 44200 <= j -> j < 44400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44200 200 v4s3_chunk_44200

theorem v4s3_chain_44200 : forall j : Nat, j < 44400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44200 44400 (Nat.le_add_right 44200 200) v4s3_chain_44000 v4s3_step_44200

theorem v4s3_chunk_44400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44400 + t) default)) = true := by decide

theorem v4s3_step_44400 : forall j : Nat, 44400 <= j -> j < 44600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44400 200 v4s3_chunk_44400

theorem v4s3_chain_44400 : forall j : Nat, j < 44600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44400 44600 (Nat.le_add_right 44400 200) v4s3_chain_44200 v4s3_step_44400

theorem v4s3_chunk_44600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44600 + t) default)) = true := by decide

theorem v4s3_step_44600 : forall j : Nat, 44600 <= j -> j < 44800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44600 200 v4s3_chunk_44600

theorem v4s3_chain_44600 : forall j : Nat, j < 44800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44600 44800 (Nat.le_add_right 44600 200) v4s3_chain_44400 v4s3_step_44600

theorem v4s3_chunk_44800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44800 + t) default)) = true := by decide

theorem v4s3_step_44800 : forall j : Nat, 44800 <= j -> j < 45000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44800 200 v4s3_chunk_44800

theorem v4s3_chain_44800 : forall j : Nat, j < 45000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44800 45000 (Nat.le_add_right 44800 200) v4s3_chain_44600 v4s3_step_44800

theorem v4s3_chunk_45000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45000 + t) default)) = true := by decide

theorem v4s3_step_45000 : forall j : Nat, 45000 <= j -> j < 45200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45000 200 v4s3_chunk_45000

theorem v4s3_chain_45000 : forall j : Nat, j < 45200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45000 45200 (Nat.le_add_right 45000 200) v4s3_chain_44800 v4s3_step_45000

theorem v4s3_chunk_45200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45200 + t) default)) = true := by decide

theorem v4s3_step_45200 : forall j : Nat, 45200 <= j -> j < 45400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45200 200 v4s3_chunk_45200

theorem v4s3_chain_45200 : forall j : Nat, j < 45400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45200 45400 (Nat.le_add_right 45200 200) v4s3_chain_45000 v4s3_step_45200

theorem v4s3_chunk_45400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45400 + t) default)) = true := by decide

theorem v4s3_step_45400 : forall j : Nat, 45400 <= j -> j < 45600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45400 200 v4s3_chunk_45400

theorem v4s3_chain_45400 : forall j : Nat, j < 45600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45400 45600 (Nat.le_add_right 45400 200) v4s3_chain_45200 v4s3_step_45400

theorem v4s3_chunk_45600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45600 + t) default)) = true := by decide

theorem v4s3_step_45600 : forall j : Nat, 45600 <= j -> j < 45800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45600 200 v4s3_chunk_45600

theorem v4s3_chain_45600 : forall j : Nat, j < 45800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45600 45800 (Nat.le_add_right 45600 200) v4s3_chain_45400 v4s3_step_45600

theorem v4s3_chunk_45800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45800 + t) default)) = true := by decide

theorem v4s3_step_45800 : forall j : Nat, 45800 <= j -> j < 46000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45800 200 v4s3_chunk_45800

theorem v4s3_chain_45800 : forall j : Nat, j < 46000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45800 46000 (Nat.le_add_right 45800 200) v4s3_chain_45600 v4s3_step_45800

theorem v4s3_chunk_46000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46000 + t) default)) = true := by decide

theorem v4s3_step_46000 : forall j : Nat, 46000 <= j -> j < 46200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46000 200 v4s3_chunk_46000

theorem v4s3_chain_46000 : forall j : Nat, j < 46200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46000 46200 (Nat.le_add_right 46000 200) v4s3_chain_45800 v4s3_step_46000

theorem v4s3_chunk_46200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46200 + t) default)) = true := by decide

theorem v4s3_step_46200 : forall j : Nat, 46200 <= j -> j < 46400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46200 200 v4s3_chunk_46200

theorem v4s3_chain_46200 : forall j : Nat, j < 46400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46200 46400 (Nat.le_add_right 46200 200) v4s3_chain_46000 v4s3_step_46200

theorem v4s3_chunk_46400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46400 + t) default)) = true := by decide

theorem v4s3_step_46400 : forall j : Nat, 46400 <= j -> j < 46600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46400 200 v4s3_chunk_46400

theorem v4s3_chain_46400 : forall j : Nat, j < 46600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46400 46600 (Nat.le_add_right 46400 200) v4s3_chain_46200 v4s3_step_46400

theorem v4s3_chunk_46600 : (List.range 192).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46600 + t) default)) = true := by decide

theorem v4s3_step_46600 : forall j : Nat, 46600 <= j -> j < 46792 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46600 192 v4s3_chunk_46600

theorem v4s3_chain_46600 : forall j : Nat, j < 46792 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46600 46792 (Nat.le_add_right 46600 192) v4s3_chain_46400 v4s3_step_46600

theorem F6s3_sound_true : F6s3_sound = true := by
  unfold F6s3_sound
  exact all_from_getD_forall (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 v4s3_chain_46600

end B5Q
