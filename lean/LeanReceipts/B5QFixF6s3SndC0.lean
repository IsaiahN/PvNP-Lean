import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixF6s3SndC0: the chunk decides for F6s3_sound_true, group 0.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4s3_chunk_0 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (0 + t) default)) = true := by decide

theorem v4s3_step_0 : forall j : Nat, 0 <= j -> j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 0 200 v4s3_chunk_0

theorem v4s3_chunk_200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (200 + t) default)) = true := by decide

theorem v4s3_step_200 : forall j : Nat, 200 <= j -> j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 200 200 v4s3_chunk_200

theorem v4s3_chunk_400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (400 + t) default)) = true := by decide

theorem v4s3_step_400 : forall j : Nat, 400 <= j -> j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 400 200 v4s3_chunk_400

theorem v4s3_chunk_600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (600 + t) default)) = true := by decide

theorem v4s3_step_600 : forall j : Nat, 600 <= j -> j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 600 200 v4s3_chunk_600

theorem v4s3_chunk_800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (800 + t) default)) = true := by decide

theorem v4s3_step_800 : forall j : Nat, 800 <= j -> j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 800 200 v4s3_chunk_800

theorem v4s3_chunk_1000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1000 + t) default)) = true := by decide

theorem v4s3_step_1000 : forall j : Nat, 1000 <= j -> j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1000 200 v4s3_chunk_1000

theorem v4s3_chunk_1200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1200 + t) default)) = true := by decide

theorem v4s3_step_1200 : forall j : Nat, 1200 <= j -> j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1200 200 v4s3_chunk_1200

theorem v4s3_chunk_1400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1400 + t) default)) = true := by decide

theorem v4s3_step_1400 : forall j : Nat, 1400 <= j -> j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1400 200 v4s3_chunk_1400

theorem v4s3_chunk_1600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1600 + t) default)) = true := by decide

theorem v4s3_step_1600 : forall j : Nat, 1600 <= j -> j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1600 200 v4s3_chunk_1600

theorem v4s3_chunk_1800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (1800 + t) default)) = true := by decide

theorem v4s3_step_1800 : forall j : Nat, 1800 <= j -> j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1800 200 v4s3_chunk_1800

theorem v4s3_chunk_2000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2000 + t) default)) = true := by decide

theorem v4s3_step_2000 : forall j : Nat, 2000 <= j -> j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2000 200 v4s3_chunk_2000

theorem v4s3_chunk_2200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2200 + t) default)) = true := by decide

theorem v4s3_step_2200 : forall j : Nat, 2200 <= j -> j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2200 200 v4s3_chunk_2200

theorem v4s3_chunk_2400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2400 + t) default)) = true := by decide

theorem v4s3_step_2400 : forall j : Nat, 2400 <= j -> j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2400 200 v4s3_chunk_2400

theorem v4s3_chunk_2600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2600 + t) default)) = true := by decide

theorem v4s3_step_2600 : forall j : Nat, 2600 <= j -> j < 2800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2600 200 v4s3_chunk_2600

theorem v4s3_chunk_2800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (2800 + t) default)) = true := by decide

theorem v4s3_step_2800 : forall j : Nat, 2800 <= j -> j < 3000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2800 200 v4s3_chunk_2800

theorem v4s3_chunk_3000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3000 + t) default)) = true := by decide

theorem v4s3_step_3000 : forall j : Nat, 3000 <= j -> j < 3200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3000 200 v4s3_chunk_3000

theorem v4s3_chunk_3200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3200 + t) default)) = true := by decide

theorem v4s3_step_3200 : forall j : Nat, 3200 <= j -> j < 3400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3200 200 v4s3_chunk_3200

theorem v4s3_chunk_3400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3400 + t) default)) = true := by decide

theorem v4s3_step_3400 : forall j : Nat, 3400 <= j -> j < 3600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3400 200 v4s3_chunk_3400

theorem v4s3_chunk_3600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3600 + t) default)) = true := by decide

theorem v4s3_step_3600 : forall j : Nat, 3600 <= j -> j < 3800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3600 200 v4s3_chunk_3600

theorem v4s3_chunk_3800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (3800 + t) default)) = true := by decide

theorem v4s3_step_3800 : forall j : Nat, 3800 <= j -> j < 4000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3800 200 v4s3_chunk_3800

theorem v4s3_chunk_4000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4000 + t) default)) = true := by decide

theorem v4s3_step_4000 : forall j : Nat, 4000 <= j -> j < 4200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4000 200 v4s3_chunk_4000

theorem v4s3_chunk_4200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4200 + t) default)) = true := by decide

theorem v4s3_step_4200 : forall j : Nat, 4200 <= j -> j < 4400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4200 200 v4s3_chunk_4200

theorem v4s3_chunk_4400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4400 + t) default)) = true := by decide

theorem v4s3_step_4400 : forall j : Nat, 4400 <= j -> j < 4600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4400 200 v4s3_chunk_4400

theorem v4s3_chunk_4600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4600 + t) default)) = true := by decide

theorem v4s3_step_4600 : forall j : Nat, 4600 <= j -> j < 4800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4600 200 v4s3_chunk_4600

theorem v4s3_chunk_4800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (4800 + t) default)) = true := by decide

theorem v4s3_step_4800 : forall j : Nat, 4800 <= j -> j < 5000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4800 200 v4s3_chunk_4800

theorem v4s3_chunk_5000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5000 + t) default)) = true := by decide

theorem v4s3_step_5000 : forall j : Nat, 5000 <= j -> j < 5200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5000 200 v4s3_chunk_5000

theorem v4s3_chunk_5200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5200 + t) default)) = true := by decide

theorem v4s3_step_5200 : forall j : Nat, 5200 <= j -> j < 5400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5200 200 v4s3_chunk_5200

theorem v4s3_chunk_5400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5400 + t) default)) = true := by decide

theorem v4s3_step_5400 : forall j : Nat, 5400 <= j -> j < 5600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5400 200 v4s3_chunk_5400

theorem v4s3_chunk_5600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5600 + t) default)) = true := by decide

theorem v4s3_step_5600 : forall j : Nat, 5600 <= j -> j < 5800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5600 200 v4s3_chunk_5600

theorem v4s3_chunk_5800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (5800 + t) default)) = true := by decide

theorem v4s3_step_5800 : forall j : Nat, 5800 <= j -> j < 6000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5800 200 v4s3_chunk_5800

theorem v4s3_chunk_6000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6000 + t) default)) = true := by decide

theorem v4s3_step_6000 : forall j : Nat, 6000 <= j -> j < 6200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6000 200 v4s3_chunk_6000

theorem v4s3_chunk_6200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6200 + t) default)) = true := by decide

theorem v4s3_step_6200 : forall j : Nat, 6200 <= j -> j < 6400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6200 200 v4s3_chunk_6200

theorem v4s3_chunk_6400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6400 + t) default)) = true := by decide

theorem v4s3_step_6400 : forall j : Nat, 6400 <= j -> j < 6600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6400 200 v4s3_chunk_6400

theorem v4s3_chunk_6600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6600 + t) default)) = true := by decide

theorem v4s3_step_6600 : forall j : Nat, 6600 <= j -> j < 6800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6600 200 v4s3_chunk_6600

theorem v4s3_chunk_6800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (6800 + t) default)) = true := by decide

theorem v4s3_step_6800 : forall j : Nat, 6800 <= j -> j < 7000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6800 200 v4s3_chunk_6800

theorem v4s3_chunk_7000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7000 + t) default)) = true := by decide

theorem v4s3_step_7000 : forall j : Nat, 7000 <= j -> j < 7200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7000 200 v4s3_chunk_7000

theorem v4s3_chunk_7200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7200 + t) default)) = true := by decide

theorem v4s3_step_7200 : forall j : Nat, 7200 <= j -> j < 7400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7200 200 v4s3_chunk_7200

theorem v4s3_chunk_7400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7400 + t) default)) = true := by decide

theorem v4s3_step_7400 : forall j : Nat, 7400 <= j -> j < 7600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7400 200 v4s3_chunk_7400

theorem v4s3_chunk_7600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7600 + t) default)) = true := by decide

theorem v4s3_step_7600 : forall j : Nat, 7600 <= j -> j < 7800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7600 200 v4s3_chunk_7600

theorem v4s3_chunk_7800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (7800 + t) default)) = true := by decide

theorem v4s3_step_7800 : forall j : Nat, 7800 <= j -> j < 8000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7800 200 v4s3_chunk_7800

end B5Q
