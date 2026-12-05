import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

import LeanReceipts.B5QFixF6s3SndC0
import LeanReceipts.B5QFixF6s3SndC1
import LeanReceipts.B5QFixF6s3SndC2
import LeanReceipts.B5QFixF6s3SndC3
import LeanReceipts.B5QFixF6s3SndC4
import LeanReceipts.B5QFixF6s3SndC5

-- B5QFixF6s3Snd: the forall_trans chain over the chunk groups (light:
-- every chunk decide is supplied by the imported group files).

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4s3_base : forall j : Nat, j < 0 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

theorem v4s3_chain_0 : forall j : Nat, j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 0 200 (Nat.le_add_right 0 200) v4s3_base v4s3_step_0

theorem v4s3_chain_200 : forall j : Nat, j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 200 400 (Nat.le_add_right 200 200) v4s3_chain_0 v4s3_step_200

theorem v4s3_chain_400 : forall j : Nat, j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 400 600 (Nat.le_add_right 400 200) v4s3_chain_200 v4s3_step_400

theorem v4s3_chain_600 : forall j : Nat, j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 600 800 (Nat.le_add_right 600 200) v4s3_chain_400 v4s3_step_600

theorem v4s3_chain_800 : forall j : Nat, j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 800 1000 (Nat.le_add_right 800 200) v4s3_chain_600 v4s3_step_800

theorem v4s3_chain_1000 : forall j : Nat, j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1000 1200 (Nat.le_add_right 1000 200) v4s3_chain_800 v4s3_step_1000

theorem v4s3_chain_1200 : forall j : Nat, j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1200 1400 (Nat.le_add_right 1200 200) v4s3_chain_1000 v4s3_step_1200

theorem v4s3_chain_1400 : forall j : Nat, j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1400 1600 (Nat.le_add_right 1400 200) v4s3_chain_1200 v4s3_step_1400

theorem v4s3_chain_1600 : forall j : Nat, j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1600 1800 (Nat.le_add_right 1600 200) v4s3_chain_1400 v4s3_step_1600

theorem v4s3_chain_1800 : forall j : Nat, j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 1800 2000 (Nat.le_add_right 1800 200) v4s3_chain_1600 v4s3_step_1800

theorem v4s3_chain_2000 : forall j : Nat, j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2000 2200 (Nat.le_add_right 2000 200) v4s3_chain_1800 v4s3_step_2000

theorem v4s3_chain_2200 : forall j : Nat, j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2200 2400 (Nat.le_add_right 2200 200) v4s3_chain_2000 v4s3_step_2200

theorem v4s3_chain_2400 : forall j : Nat, j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2400 2600 (Nat.le_add_right 2400 200) v4s3_chain_2200 v4s3_step_2400

theorem v4s3_chain_2600 : forall j : Nat, j < 2800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2600 2800 (Nat.le_add_right 2600 200) v4s3_chain_2400 v4s3_step_2600

theorem v4s3_chain_2800 : forall j : Nat, j < 3000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 2800 3000 (Nat.le_add_right 2800 200) v4s3_chain_2600 v4s3_step_2800

theorem v4s3_chain_3000 : forall j : Nat, j < 3200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3000 3200 (Nat.le_add_right 3000 200) v4s3_chain_2800 v4s3_step_3000

theorem v4s3_chain_3200 : forall j : Nat, j < 3400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3200 3400 (Nat.le_add_right 3200 200) v4s3_chain_3000 v4s3_step_3200

theorem v4s3_chain_3400 : forall j : Nat, j < 3600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3400 3600 (Nat.le_add_right 3400 200) v4s3_chain_3200 v4s3_step_3400

theorem v4s3_chain_3600 : forall j : Nat, j < 3800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3600 3800 (Nat.le_add_right 3600 200) v4s3_chain_3400 v4s3_step_3600

theorem v4s3_chain_3800 : forall j : Nat, j < 4000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 3800 4000 (Nat.le_add_right 3800 200) v4s3_chain_3600 v4s3_step_3800

theorem v4s3_chain_4000 : forall j : Nat, j < 4200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4000 4200 (Nat.le_add_right 4000 200) v4s3_chain_3800 v4s3_step_4000

theorem v4s3_chain_4200 : forall j : Nat, j < 4400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4200 4400 (Nat.le_add_right 4200 200) v4s3_chain_4000 v4s3_step_4200

theorem v4s3_chain_4400 : forall j : Nat, j < 4600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4400 4600 (Nat.le_add_right 4400 200) v4s3_chain_4200 v4s3_step_4400

theorem v4s3_chain_4600 : forall j : Nat, j < 4800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4600 4800 (Nat.le_add_right 4600 200) v4s3_chain_4400 v4s3_step_4600

theorem v4s3_chain_4800 : forall j : Nat, j < 5000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 4800 5000 (Nat.le_add_right 4800 200) v4s3_chain_4600 v4s3_step_4800

theorem v4s3_chain_5000 : forall j : Nat, j < 5200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5000 5200 (Nat.le_add_right 5000 200) v4s3_chain_4800 v4s3_step_5000

theorem v4s3_chain_5200 : forall j : Nat, j < 5400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5200 5400 (Nat.le_add_right 5200 200) v4s3_chain_5000 v4s3_step_5200

theorem v4s3_chain_5400 : forall j : Nat, j < 5600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5400 5600 (Nat.le_add_right 5400 200) v4s3_chain_5200 v4s3_step_5400

theorem v4s3_chain_5600 : forall j : Nat, j < 5800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5600 5800 (Nat.le_add_right 5600 200) v4s3_chain_5400 v4s3_step_5600

theorem v4s3_chain_5800 : forall j : Nat, j < 6000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 5800 6000 (Nat.le_add_right 5800 200) v4s3_chain_5600 v4s3_step_5800

theorem v4s3_chain_6000 : forall j : Nat, j < 6200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6000 6200 (Nat.le_add_right 6000 200) v4s3_chain_5800 v4s3_step_6000

theorem v4s3_chain_6200 : forall j : Nat, j < 6400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6200 6400 (Nat.le_add_right 6200 200) v4s3_chain_6000 v4s3_step_6200

theorem v4s3_chain_6400 : forall j : Nat, j < 6600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6400 6600 (Nat.le_add_right 6400 200) v4s3_chain_6200 v4s3_step_6400

theorem v4s3_chain_6600 : forall j : Nat, j < 6800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6600 6800 (Nat.le_add_right 6600 200) v4s3_chain_6400 v4s3_step_6600

theorem v4s3_chain_6800 : forall j : Nat, j < 7000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 6800 7000 (Nat.le_add_right 6800 200) v4s3_chain_6600 v4s3_step_6800

theorem v4s3_chain_7000 : forall j : Nat, j < 7200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7000 7200 (Nat.le_add_right 7000 200) v4s3_chain_6800 v4s3_step_7000

theorem v4s3_chain_7200 : forall j : Nat, j < 7400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7200 7400 (Nat.le_add_right 7200 200) v4s3_chain_7000 v4s3_step_7200

theorem v4s3_chain_7400 : forall j : Nat, j < 7600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7400 7600 (Nat.le_add_right 7400 200) v4s3_chain_7200 v4s3_step_7400

theorem v4s3_chain_7600 : forall j : Nat, j < 7800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7600 7800 (Nat.le_add_right 7600 200) v4s3_chain_7400 v4s3_step_7600

theorem v4s3_chain_7800 : forall j : Nat, j < 8000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 7800 8000 (Nat.le_add_right 7800 200) v4s3_chain_7600 v4s3_step_7800

theorem v4s3_chain_8000 : forall j : Nat, j < 8200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8000 8200 (Nat.le_add_right 8000 200) v4s3_chain_7800 v4s3_step_8000

theorem v4s3_chain_8200 : forall j : Nat, j < 8400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8200 8400 (Nat.le_add_right 8200 200) v4s3_chain_8000 v4s3_step_8200

theorem v4s3_chain_8400 : forall j : Nat, j < 8600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8400 8600 (Nat.le_add_right 8400 200) v4s3_chain_8200 v4s3_step_8400

theorem v4s3_chain_8600 : forall j : Nat, j < 8800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8600 8800 (Nat.le_add_right 8600 200) v4s3_chain_8400 v4s3_step_8600

theorem v4s3_chain_8800 : forall j : Nat, j < 9000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 8800 9000 (Nat.le_add_right 8800 200) v4s3_chain_8600 v4s3_step_8800

theorem v4s3_chain_9000 : forall j : Nat, j < 9200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9000 9200 (Nat.le_add_right 9000 200) v4s3_chain_8800 v4s3_step_9000

theorem v4s3_chain_9200 : forall j : Nat, j < 9400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9200 9400 (Nat.le_add_right 9200 200) v4s3_chain_9000 v4s3_step_9200

theorem v4s3_chain_9400 : forall j : Nat, j < 9600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9400 9600 (Nat.le_add_right 9400 200) v4s3_chain_9200 v4s3_step_9400

theorem v4s3_chain_9600 : forall j : Nat, j < 9800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9600 9800 (Nat.le_add_right 9600 200) v4s3_chain_9400 v4s3_step_9600

theorem v4s3_chain_9800 : forall j : Nat, j < 10000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 9800 10000 (Nat.le_add_right 9800 200) v4s3_chain_9600 v4s3_step_9800

theorem v4s3_chain_10000 : forall j : Nat, j < 10200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10000 10200 (Nat.le_add_right 10000 200) v4s3_chain_9800 v4s3_step_10000

theorem v4s3_chain_10200 : forall j : Nat, j < 10400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10200 10400 (Nat.le_add_right 10200 200) v4s3_chain_10000 v4s3_step_10200

theorem v4s3_chain_10400 : forall j : Nat, j < 10600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10400 10600 (Nat.le_add_right 10400 200) v4s3_chain_10200 v4s3_step_10400

theorem v4s3_chain_10600 : forall j : Nat, j < 10800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10600 10800 (Nat.le_add_right 10600 200) v4s3_chain_10400 v4s3_step_10600

theorem v4s3_chain_10800 : forall j : Nat, j < 11000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 10800 11000 (Nat.le_add_right 10800 200) v4s3_chain_10600 v4s3_step_10800

theorem v4s3_chain_11000 : forall j : Nat, j < 11200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11000 11200 (Nat.le_add_right 11000 200) v4s3_chain_10800 v4s3_step_11000

theorem v4s3_chain_11200 : forall j : Nat, j < 11400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11200 11400 (Nat.le_add_right 11200 200) v4s3_chain_11000 v4s3_step_11200

theorem v4s3_chain_11400 : forall j : Nat, j < 11600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11400 11600 (Nat.le_add_right 11400 200) v4s3_chain_11200 v4s3_step_11400

theorem v4s3_chain_11600 : forall j : Nat, j < 11800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11600 11800 (Nat.le_add_right 11600 200) v4s3_chain_11400 v4s3_step_11600

theorem v4s3_chain_11800 : forall j : Nat, j < 12000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 11800 12000 (Nat.le_add_right 11800 200) v4s3_chain_11600 v4s3_step_11800

theorem v4s3_chain_12000 : forall j : Nat, j < 12200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12000 12200 (Nat.le_add_right 12000 200) v4s3_chain_11800 v4s3_step_12000

theorem v4s3_chain_12200 : forall j : Nat, j < 12400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12200 12400 (Nat.le_add_right 12200 200) v4s3_chain_12000 v4s3_step_12200

theorem v4s3_chain_12400 : forall j : Nat, j < 12600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12400 12600 (Nat.le_add_right 12400 200) v4s3_chain_12200 v4s3_step_12400

theorem v4s3_chain_12600 : forall j : Nat, j < 12800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12600 12800 (Nat.le_add_right 12600 200) v4s3_chain_12400 v4s3_step_12600

theorem v4s3_chain_12800 : forall j : Nat, j < 13000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 12800 13000 (Nat.le_add_right 12800 200) v4s3_chain_12600 v4s3_step_12800

theorem v4s3_chain_13000 : forall j : Nat, j < 13200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13000 13200 (Nat.le_add_right 13000 200) v4s3_chain_12800 v4s3_step_13000

theorem v4s3_chain_13200 : forall j : Nat, j < 13400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13200 13400 (Nat.le_add_right 13200 200) v4s3_chain_13000 v4s3_step_13200

theorem v4s3_chain_13400 : forall j : Nat, j < 13600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13400 13600 (Nat.le_add_right 13400 200) v4s3_chain_13200 v4s3_step_13400

theorem v4s3_chain_13600 : forall j : Nat, j < 13800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13600 13800 (Nat.le_add_right 13600 200) v4s3_chain_13400 v4s3_step_13600

theorem v4s3_chain_13800 : forall j : Nat, j < 14000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 13800 14000 (Nat.le_add_right 13800 200) v4s3_chain_13600 v4s3_step_13800

theorem v4s3_chain_14000 : forall j : Nat, j < 14200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14000 14200 (Nat.le_add_right 14000 200) v4s3_chain_13800 v4s3_step_14000

theorem v4s3_chain_14200 : forall j : Nat, j < 14400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14200 14400 (Nat.le_add_right 14200 200) v4s3_chain_14000 v4s3_step_14200

theorem v4s3_chain_14400 : forall j : Nat, j < 14600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14400 14600 (Nat.le_add_right 14400 200) v4s3_chain_14200 v4s3_step_14400

theorem v4s3_chain_14600 : forall j : Nat, j < 14800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14600 14800 (Nat.le_add_right 14600 200) v4s3_chain_14400 v4s3_step_14600

theorem v4s3_chain_14800 : forall j : Nat, j < 15000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 14800 15000 (Nat.le_add_right 14800 200) v4s3_chain_14600 v4s3_step_14800

theorem v4s3_chain_15000 : forall j : Nat, j < 15200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15000 15200 (Nat.le_add_right 15000 200) v4s3_chain_14800 v4s3_step_15000

theorem v4s3_chain_15200 : forall j : Nat, j < 15400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15200 15400 (Nat.le_add_right 15200 200) v4s3_chain_15000 v4s3_step_15200

theorem v4s3_chain_15400 : forall j : Nat, j < 15600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15400 15600 (Nat.le_add_right 15400 200) v4s3_chain_15200 v4s3_step_15400

theorem v4s3_chain_15600 : forall j : Nat, j < 15800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15600 15800 (Nat.le_add_right 15600 200) v4s3_chain_15400 v4s3_step_15600

theorem v4s3_chain_15800 : forall j : Nat, j < 16000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 15800 16000 (Nat.le_add_right 15800 200) v4s3_chain_15600 v4s3_step_15800

theorem v4s3_chain_16000 : forall j : Nat, j < 16200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16000 16200 (Nat.le_add_right 16000 200) v4s3_chain_15800 v4s3_step_16000

theorem v4s3_chain_16200 : forall j : Nat, j < 16400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16200 16400 (Nat.le_add_right 16200 200) v4s3_chain_16000 v4s3_step_16200

theorem v4s3_chain_16400 : forall j : Nat, j < 16600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16400 16600 (Nat.le_add_right 16400 200) v4s3_chain_16200 v4s3_step_16400

theorem v4s3_chain_16600 : forall j : Nat, j < 16800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16600 16800 (Nat.le_add_right 16600 200) v4s3_chain_16400 v4s3_step_16600

theorem v4s3_chain_16800 : forall j : Nat, j < 17000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 16800 17000 (Nat.le_add_right 16800 200) v4s3_chain_16600 v4s3_step_16800

theorem v4s3_chain_17000 : forall j : Nat, j < 17200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17000 17200 (Nat.le_add_right 17000 200) v4s3_chain_16800 v4s3_step_17000

theorem v4s3_chain_17200 : forall j : Nat, j < 17400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17200 17400 (Nat.le_add_right 17200 200) v4s3_chain_17000 v4s3_step_17200

theorem v4s3_chain_17400 : forall j : Nat, j < 17600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17400 17600 (Nat.le_add_right 17400 200) v4s3_chain_17200 v4s3_step_17400

theorem v4s3_chain_17600 : forall j : Nat, j < 17800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17600 17800 (Nat.le_add_right 17600 200) v4s3_chain_17400 v4s3_step_17600

theorem v4s3_chain_17800 : forall j : Nat, j < 18000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 17800 18000 (Nat.le_add_right 17800 200) v4s3_chain_17600 v4s3_step_17800

theorem v4s3_chain_18000 : forall j : Nat, j < 18200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18000 18200 (Nat.le_add_right 18000 200) v4s3_chain_17800 v4s3_step_18000

theorem v4s3_chain_18200 : forall j : Nat, j < 18400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18200 18400 (Nat.le_add_right 18200 200) v4s3_chain_18000 v4s3_step_18200

theorem v4s3_chain_18400 : forall j : Nat, j < 18600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18400 18600 (Nat.le_add_right 18400 200) v4s3_chain_18200 v4s3_step_18400

theorem v4s3_chain_18600 : forall j : Nat, j < 18800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18600 18800 (Nat.le_add_right 18600 200) v4s3_chain_18400 v4s3_step_18600

theorem v4s3_chain_18800 : forall j : Nat, j < 19000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 18800 19000 (Nat.le_add_right 18800 200) v4s3_chain_18600 v4s3_step_18800

theorem v4s3_chain_19000 : forall j : Nat, j < 19200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19000 19200 (Nat.le_add_right 19000 200) v4s3_chain_18800 v4s3_step_19000

theorem v4s3_chain_19200 : forall j : Nat, j < 19400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19200 19400 (Nat.le_add_right 19200 200) v4s3_chain_19000 v4s3_step_19200

theorem v4s3_chain_19400 : forall j : Nat, j < 19600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19400 19600 (Nat.le_add_right 19400 200) v4s3_chain_19200 v4s3_step_19400

theorem v4s3_chain_19600 : forall j : Nat, j < 19800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19600 19800 (Nat.le_add_right 19600 200) v4s3_chain_19400 v4s3_step_19600

theorem v4s3_chain_19800 : forall j : Nat, j < 20000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 19800 20000 (Nat.le_add_right 19800 200) v4s3_chain_19600 v4s3_step_19800

theorem v4s3_chain_20000 : forall j : Nat, j < 20200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20000 20200 (Nat.le_add_right 20000 200) v4s3_chain_19800 v4s3_step_20000

theorem v4s3_chain_20200 : forall j : Nat, j < 20400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20200 20400 (Nat.le_add_right 20200 200) v4s3_chain_20000 v4s3_step_20200

theorem v4s3_chain_20400 : forall j : Nat, j < 20600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20400 20600 (Nat.le_add_right 20400 200) v4s3_chain_20200 v4s3_step_20400

theorem v4s3_chain_20600 : forall j : Nat, j < 20800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20600 20800 (Nat.le_add_right 20600 200) v4s3_chain_20400 v4s3_step_20600

theorem v4s3_chain_20800 : forall j : Nat, j < 21000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 20800 21000 (Nat.le_add_right 20800 200) v4s3_chain_20600 v4s3_step_20800

theorem v4s3_chain_21000 : forall j : Nat, j < 21200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21000 21200 (Nat.le_add_right 21000 200) v4s3_chain_20800 v4s3_step_21000

theorem v4s3_chain_21200 : forall j : Nat, j < 21400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21200 21400 (Nat.le_add_right 21200 200) v4s3_chain_21000 v4s3_step_21200

theorem v4s3_chain_21400 : forall j : Nat, j < 21600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21400 21600 (Nat.le_add_right 21400 200) v4s3_chain_21200 v4s3_step_21400

theorem v4s3_chain_21600 : forall j : Nat, j < 21800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21600 21800 (Nat.le_add_right 21600 200) v4s3_chain_21400 v4s3_step_21600

theorem v4s3_chain_21800 : forall j : Nat, j < 22000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 21800 22000 (Nat.le_add_right 21800 200) v4s3_chain_21600 v4s3_step_21800

theorem v4s3_chain_22000 : forall j : Nat, j < 22200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22000 22200 (Nat.le_add_right 22000 200) v4s3_chain_21800 v4s3_step_22000

theorem v4s3_chain_22200 : forall j : Nat, j < 22400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22200 22400 (Nat.le_add_right 22200 200) v4s3_chain_22000 v4s3_step_22200

theorem v4s3_chain_22400 : forall j : Nat, j < 22600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22400 22600 (Nat.le_add_right 22400 200) v4s3_chain_22200 v4s3_step_22400

theorem v4s3_chain_22600 : forall j : Nat, j < 22800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22600 22800 (Nat.le_add_right 22600 200) v4s3_chain_22400 v4s3_step_22600

theorem v4s3_chain_22800 : forall j : Nat, j < 23000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 22800 23000 (Nat.le_add_right 22800 200) v4s3_chain_22600 v4s3_step_22800

theorem v4s3_chain_23000 : forall j : Nat, j < 23200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23000 23200 (Nat.le_add_right 23000 200) v4s3_chain_22800 v4s3_step_23000

theorem v4s3_chain_23200 : forall j : Nat, j < 23400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23200 23400 (Nat.le_add_right 23200 200) v4s3_chain_23000 v4s3_step_23200

theorem v4s3_chain_23400 : forall j : Nat, j < 23600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23400 23600 (Nat.le_add_right 23400 200) v4s3_chain_23200 v4s3_step_23400

theorem v4s3_chain_23600 : forall j : Nat, j < 23800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23600 23800 (Nat.le_add_right 23600 200) v4s3_chain_23400 v4s3_step_23600

theorem v4s3_chain_23800 : forall j : Nat, j < 24000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 23800 24000 (Nat.le_add_right 23800 200) v4s3_chain_23600 v4s3_step_23800

theorem v4s3_chain_24000 : forall j : Nat, j < 24200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24000 24200 (Nat.le_add_right 24000 200) v4s3_chain_23800 v4s3_step_24000

theorem v4s3_chain_24200 : forall j : Nat, j < 24400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24200 24400 (Nat.le_add_right 24200 200) v4s3_chain_24000 v4s3_step_24200

theorem v4s3_chain_24400 : forall j : Nat, j < 24600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24400 24600 (Nat.le_add_right 24400 200) v4s3_chain_24200 v4s3_step_24400

theorem v4s3_chain_24600 : forall j : Nat, j < 24800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24600 24800 (Nat.le_add_right 24600 200) v4s3_chain_24400 v4s3_step_24600

theorem v4s3_chain_24800 : forall j : Nat, j < 25000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24800 25000 (Nat.le_add_right 24800 200) v4s3_chain_24600 v4s3_step_24800

theorem v4s3_chain_25000 : forall j : Nat, j < 25200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25000 25200 (Nat.le_add_right 25000 200) v4s3_chain_24800 v4s3_step_25000

theorem v4s3_chain_25200 : forall j : Nat, j < 25400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25200 25400 (Nat.le_add_right 25200 200) v4s3_chain_25000 v4s3_step_25200

theorem v4s3_chain_25400 : forall j : Nat, j < 25600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25400 25600 (Nat.le_add_right 25400 200) v4s3_chain_25200 v4s3_step_25400

theorem v4s3_chain_25600 : forall j : Nat, j < 25800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25600 25800 (Nat.le_add_right 25600 200) v4s3_chain_25400 v4s3_step_25600

theorem v4s3_chain_25800 : forall j : Nat, j < 26000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25800 26000 (Nat.le_add_right 25800 200) v4s3_chain_25600 v4s3_step_25800

theorem v4s3_chain_26000 : forall j : Nat, j < 26200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26000 26200 (Nat.le_add_right 26000 200) v4s3_chain_25800 v4s3_step_26000

theorem v4s3_chain_26200 : forall j : Nat, j < 26400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26200 26400 (Nat.le_add_right 26200 200) v4s3_chain_26000 v4s3_step_26200

theorem v4s3_chain_26400 : forall j : Nat, j < 26600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26400 26600 (Nat.le_add_right 26400 200) v4s3_chain_26200 v4s3_step_26400

theorem v4s3_chain_26600 : forall j : Nat, j < 26800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26600 26800 (Nat.le_add_right 26600 200) v4s3_chain_26400 v4s3_step_26600

theorem v4s3_chain_26800 : forall j : Nat, j < 27000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26800 27000 (Nat.le_add_right 26800 200) v4s3_chain_26600 v4s3_step_26800

theorem v4s3_chain_27000 : forall j : Nat, j < 27200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27000 27200 (Nat.le_add_right 27000 200) v4s3_chain_26800 v4s3_step_27000

theorem v4s3_chain_27200 : forall j : Nat, j < 27400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27200 27400 (Nat.le_add_right 27200 200) v4s3_chain_27000 v4s3_step_27200

theorem v4s3_chain_27400 : forall j : Nat, j < 27600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27400 27600 (Nat.le_add_right 27400 200) v4s3_chain_27200 v4s3_step_27400

theorem v4s3_chain_27600 : forall j : Nat, j < 27800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27600 27800 (Nat.le_add_right 27600 200) v4s3_chain_27400 v4s3_step_27600

theorem v4s3_chain_27800 : forall j : Nat, j < 28000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27800 28000 (Nat.le_add_right 27800 200) v4s3_chain_27600 v4s3_step_27800

theorem v4s3_chain_28000 : forall j : Nat, j < 28200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28000 28200 (Nat.le_add_right 28000 200) v4s3_chain_27800 v4s3_step_28000

theorem v4s3_chain_28200 : forall j : Nat, j < 28400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28200 28400 (Nat.le_add_right 28200 200) v4s3_chain_28000 v4s3_step_28200

theorem v4s3_chain_28400 : forall j : Nat, j < 28600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28400 28600 (Nat.le_add_right 28400 200) v4s3_chain_28200 v4s3_step_28400

theorem v4s3_chain_28600 : forall j : Nat, j < 28800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28600 28800 (Nat.le_add_right 28600 200) v4s3_chain_28400 v4s3_step_28600

theorem v4s3_chain_28800 : forall j : Nat, j < 29000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28800 29000 (Nat.le_add_right 28800 200) v4s3_chain_28600 v4s3_step_28800

theorem v4s3_chain_29000 : forall j : Nat, j < 29200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29000 29200 (Nat.le_add_right 29000 200) v4s3_chain_28800 v4s3_step_29000

theorem v4s3_chain_29200 : forall j : Nat, j < 29400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29200 29400 (Nat.le_add_right 29200 200) v4s3_chain_29000 v4s3_step_29200

theorem v4s3_chain_29400 : forall j : Nat, j < 29600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29400 29600 (Nat.le_add_right 29400 200) v4s3_chain_29200 v4s3_step_29400

theorem v4s3_chain_29600 : forall j : Nat, j < 29800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29600 29800 (Nat.le_add_right 29600 200) v4s3_chain_29400 v4s3_step_29600

theorem v4s3_chain_29800 : forall j : Nat, j < 30000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29800 30000 (Nat.le_add_right 29800 200) v4s3_chain_29600 v4s3_step_29800

theorem v4s3_chain_30000 : forall j : Nat, j < 30200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30000 30200 (Nat.le_add_right 30000 200) v4s3_chain_29800 v4s3_step_30000

theorem v4s3_chain_30200 : forall j : Nat, j < 30400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30200 30400 (Nat.le_add_right 30200 200) v4s3_chain_30000 v4s3_step_30200

theorem v4s3_chain_30400 : forall j : Nat, j < 30600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30400 30600 (Nat.le_add_right 30400 200) v4s3_chain_30200 v4s3_step_30400

theorem v4s3_chain_30600 : forall j : Nat, j < 30800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30600 30800 (Nat.le_add_right 30600 200) v4s3_chain_30400 v4s3_step_30600

theorem v4s3_chain_30800 : forall j : Nat, j < 31000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30800 31000 (Nat.le_add_right 30800 200) v4s3_chain_30600 v4s3_step_30800

theorem v4s3_chain_31000 : forall j : Nat, j < 31200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31000 31200 (Nat.le_add_right 31000 200) v4s3_chain_30800 v4s3_step_31000

theorem v4s3_chain_31200 : forall j : Nat, j < 31400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31200 31400 (Nat.le_add_right 31200 200) v4s3_chain_31000 v4s3_step_31200

theorem v4s3_chain_31400 : forall j : Nat, j < 31600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31400 31600 (Nat.le_add_right 31400 200) v4s3_chain_31200 v4s3_step_31400

theorem v4s3_chain_31600 : forall j : Nat, j < 31800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31600 31800 (Nat.le_add_right 31600 200) v4s3_chain_31400 v4s3_step_31600

theorem v4s3_chain_31800 : forall j : Nat, j < 32000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31800 32000 (Nat.le_add_right 31800 200) v4s3_chain_31600 v4s3_step_31800

theorem v4s3_chain_32000 : forall j : Nat, j < 32200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32000 32200 (Nat.le_add_right 32000 200) v4s3_chain_31800 v4s3_step_32000

theorem v4s3_chain_32200 : forall j : Nat, j < 32400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32200 32400 (Nat.le_add_right 32200 200) v4s3_chain_32000 v4s3_step_32200

theorem v4s3_chain_32400 : forall j : Nat, j < 32600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32400 32600 (Nat.le_add_right 32400 200) v4s3_chain_32200 v4s3_step_32400

theorem v4s3_chain_32600 : forall j : Nat, j < 32800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32600 32800 (Nat.le_add_right 32600 200) v4s3_chain_32400 v4s3_step_32600

theorem v4s3_chain_32800 : forall j : Nat, j < 33000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 32800 33000 (Nat.le_add_right 32800 200) v4s3_chain_32600 v4s3_step_32800

theorem v4s3_chain_33000 : forall j : Nat, j < 33200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33000 33200 (Nat.le_add_right 33000 200) v4s3_chain_32800 v4s3_step_33000

theorem v4s3_chain_33200 : forall j : Nat, j < 33400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33200 33400 (Nat.le_add_right 33200 200) v4s3_chain_33000 v4s3_step_33200

theorem v4s3_chain_33400 : forall j : Nat, j < 33600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33400 33600 (Nat.le_add_right 33400 200) v4s3_chain_33200 v4s3_step_33400

theorem v4s3_chain_33600 : forall j : Nat, j < 33800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33600 33800 (Nat.le_add_right 33600 200) v4s3_chain_33400 v4s3_step_33600

theorem v4s3_chain_33800 : forall j : Nat, j < 34000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 33800 34000 (Nat.le_add_right 33800 200) v4s3_chain_33600 v4s3_step_33800

theorem v4s3_chain_34000 : forall j : Nat, j < 34200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34000 34200 (Nat.le_add_right 34000 200) v4s3_chain_33800 v4s3_step_34000

theorem v4s3_chain_34200 : forall j : Nat, j < 34400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34200 34400 (Nat.le_add_right 34200 200) v4s3_chain_34000 v4s3_step_34200

theorem v4s3_chain_34400 : forall j : Nat, j < 34600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34400 34600 (Nat.le_add_right 34400 200) v4s3_chain_34200 v4s3_step_34400

theorem v4s3_chain_34600 : forall j : Nat, j < 34800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34600 34800 (Nat.le_add_right 34600 200) v4s3_chain_34400 v4s3_step_34600

theorem v4s3_chain_34800 : forall j : Nat, j < 35000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 34800 35000 (Nat.le_add_right 34800 200) v4s3_chain_34600 v4s3_step_34800

theorem v4s3_chain_35000 : forall j : Nat, j < 35200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35000 35200 (Nat.le_add_right 35000 200) v4s3_chain_34800 v4s3_step_35000

theorem v4s3_chain_35200 : forall j : Nat, j < 35400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35200 35400 (Nat.le_add_right 35200 200) v4s3_chain_35000 v4s3_step_35200

theorem v4s3_chain_35400 : forall j : Nat, j < 35600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35400 35600 (Nat.le_add_right 35400 200) v4s3_chain_35200 v4s3_step_35400

theorem v4s3_chain_35600 : forall j : Nat, j < 35800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35600 35800 (Nat.le_add_right 35600 200) v4s3_chain_35400 v4s3_step_35600

theorem v4s3_chain_35800 : forall j : Nat, j < 36000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 35800 36000 (Nat.le_add_right 35800 200) v4s3_chain_35600 v4s3_step_35800

theorem v4s3_chain_36000 : forall j : Nat, j < 36200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36000 36200 (Nat.le_add_right 36000 200) v4s3_chain_35800 v4s3_step_36000

theorem v4s3_chain_36200 : forall j : Nat, j < 36400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36200 36400 (Nat.le_add_right 36200 200) v4s3_chain_36000 v4s3_step_36200

theorem v4s3_chain_36400 : forall j : Nat, j < 36600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36400 36600 (Nat.le_add_right 36400 200) v4s3_chain_36200 v4s3_step_36400

theorem v4s3_chain_36600 : forall j : Nat, j < 36800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36600 36800 (Nat.le_add_right 36600 200) v4s3_chain_36400 v4s3_step_36600

theorem v4s3_chain_36800 : forall j : Nat, j < 37000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 36800 37000 (Nat.le_add_right 36800 200) v4s3_chain_36600 v4s3_step_36800

theorem v4s3_chain_37000 : forall j : Nat, j < 37200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37000 37200 (Nat.le_add_right 37000 200) v4s3_chain_36800 v4s3_step_37000

theorem v4s3_chain_37200 : forall j : Nat, j < 37400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37200 37400 (Nat.le_add_right 37200 200) v4s3_chain_37000 v4s3_step_37200

theorem v4s3_chain_37400 : forall j : Nat, j < 37600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37400 37600 (Nat.le_add_right 37400 200) v4s3_chain_37200 v4s3_step_37400

theorem v4s3_chain_37600 : forall j : Nat, j < 37800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37600 37800 (Nat.le_add_right 37600 200) v4s3_chain_37400 v4s3_step_37600

theorem v4s3_chain_37800 : forall j : Nat, j < 38000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 37800 38000 (Nat.le_add_right 37800 200) v4s3_chain_37600 v4s3_step_37800

theorem v4s3_chain_38000 : forall j : Nat, j < 38200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38000 38200 (Nat.le_add_right 38000 200) v4s3_chain_37800 v4s3_step_38000

theorem v4s3_chain_38200 : forall j : Nat, j < 38400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38200 38400 (Nat.le_add_right 38200 200) v4s3_chain_38000 v4s3_step_38200

theorem v4s3_chain_38400 : forall j : Nat, j < 38600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38400 38600 (Nat.le_add_right 38400 200) v4s3_chain_38200 v4s3_step_38400

theorem v4s3_chain_38600 : forall j : Nat, j < 38800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38600 38800 (Nat.le_add_right 38600 200) v4s3_chain_38400 v4s3_step_38600

theorem v4s3_chain_38800 : forall j : Nat, j < 39000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 38800 39000 (Nat.le_add_right 38800 200) v4s3_chain_38600 v4s3_step_38800

theorem v4s3_chain_39000 : forall j : Nat, j < 39200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39000 39200 (Nat.le_add_right 39000 200) v4s3_chain_38800 v4s3_step_39000

theorem v4s3_chain_39200 : forall j : Nat, j < 39400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39200 39400 (Nat.le_add_right 39200 200) v4s3_chain_39000 v4s3_step_39200

theorem v4s3_chain_39400 : forall j : Nat, j < 39600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39400 39600 (Nat.le_add_right 39400 200) v4s3_chain_39200 v4s3_step_39400

theorem v4s3_chain_39600 : forall j : Nat, j < 39800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39600 39800 (Nat.le_add_right 39600 200) v4s3_chain_39400 v4s3_step_39600

theorem v4s3_chain_39800 : forall j : Nat, j < 40000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 39800 40000 (Nat.le_add_right 39800 200) v4s3_chain_39600 v4s3_step_39800

theorem v4s3_chain_40000 : forall j : Nat, j < 40200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40000 40200 (Nat.le_add_right 40000 200) v4s3_chain_39800 v4s3_step_40000

theorem v4s3_chain_40200 : forall j : Nat, j < 40400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40200 40400 (Nat.le_add_right 40200 200) v4s3_chain_40000 v4s3_step_40200

theorem v4s3_chain_40400 : forall j : Nat, j < 40600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40400 40600 (Nat.le_add_right 40400 200) v4s3_chain_40200 v4s3_step_40400

theorem v4s3_chain_40600 : forall j : Nat, j < 40800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40600 40800 (Nat.le_add_right 40600 200) v4s3_chain_40400 v4s3_step_40600

theorem v4s3_chain_40800 : forall j : Nat, j < 41000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40800 41000 (Nat.le_add_right 40800 200) v4s3_chain_40600 v4s3_step_40800

theorem v4s3_chain_41000 : forall j : Nat, j < 41200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41000 41200 (Nat.le_add_right 41000 200) v4s3_chain_40800 v4s3_step_41000

theorem v4s3_chain_41200 : forall j : Nat, j < 41400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41200 41400 (Nat.le_add_right 41200 200) v4s3_chain_41000 v4s3_step_41200

theorem v4s3_chain_41400 : forall j : Nat, j < 41600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41400 41600 (Nat.le_add_right 41400 200) v4s3_chain_41200 v4s3_step_41400

theorem v4s3_chain_41600 : forall j : Nat, j < 41800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41600 41800 (Nat.le_add_right 41600 200) v4s3_chain_41400 v4s3_step_41600

theorem v4s3_chain_41800 : forall j : Nat, j < 42000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41800 42000 (Nat.le_add_right 41800 200) v4s3_chain_41600 v4s3_step_41800

theorem v4s3_chain_42000 : forall j : Nat, j < 42200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42000 42200 (Nat.le_add_right 42000 200) v4s3_chain_41800 v4s3_step_42000

theorem v4s3_chain_42200 : forall j : Nat, j < 42400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42200 42400 (Nat.le_add_right 42200 200) v4s3_chain_42000 v4s3_step_42200

theorem v4s3_chain_42400 : forall j : Nat, j < 42600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42400 42600 (Nat.le_add_right 42400 200) v4s3_chain_42200 v4s3_step_42400

theorem v4s3_chain_42600 : forall j : Nat, j < 42800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42600 42800 (Nat.le_add_right 42600 200) v4s3_chain_42400 v4s3_step_42600

theorem v4s3_chain_42800 : forall j : Nat, j < 43000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42800 43000 (Nat.le_add_right 42800 200) v4s3_chain_42600 v4s3_step_42800

theorem v4s3_chain_43000 : forall j : Nat, j < 43200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43000 43200 (Nat.le_add_right 43000 200) v4s3_chain_42800 v4s3_step_43000

theorem v4s3_chain_43200 : forall j : Nat, j < 43400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43200 43400 (Nat.le_add_right 43200 200) v4s3_chain_43000 v4s3_step_43200

theorem v4s3_chain_43400 : forall j : Nat, j < 43600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43400 43600 (Nat.le_add_right 43400 200) v4s3_chain_43200 v4s3_step_43400

theorem v4s3_chain_43600 : forall j : Nat, j < 43800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43600 43800 (Nat.le_add_right 43600 200) v4s3_chain_43400 v4s3_step_43600

theorem v4s3_chain_43800 : forall j : Nat, j < 44000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43800 44000 (Nat.le_add_right 43800 200) v4s3_chain_43600 v4s3_step_43800

theorem v4s3_chain_44000 : forall j : Nat, j < 44200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44000 44200 (Nat.le_add_right 44000 200) v4s3_chain_43800 v4s3_step_44000

theorem v4s3_chain_44200 : forall j : Nat, j < 44400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44200 44400 (Nat.le_add_right 44200 200) v4s3_chain_44000 v4s3_step_44200

theorem v4s3_chain_44400 : forall j : Nat, j < 44600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44400 44600 (Nat.le_add_right 44400 200) v4s3_chain_44200 v4s3_step_44400

theorem v4s3_chain_44600 : forall j : Nat, j < 44800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44600 44800 (Nat.le_add_right 44600 200) v4s3_chain_44400 v4s3_step_44600

theorem v4s3_chain_44800 : forall j : Nat, j < 45000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44800 45000 (Nat.le_add_right 44800 200) v4s3_chain_44600 v4s3_step_44800

theorem v4s3_chain_45000 : forall j : Nat, j < 45200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45000 45200 (Nat.le_add_right 45000 200) v4s3_chain_44800 v4s3_step_45000

theorem v4s3_chain_45200 : forall j : Nat, j < 45400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45200 45400 (Nat.le_add_right 45200 200) v4s3_chain_45000 v4s3_step_45200

theorem v4s3_chain_45400 : forall j : Nat, j < 45600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45400 45600 (Nat.le_add_right 45400 200) v4s3_chain_45200 v4s3_step_45400

theorem v4s3_chain_45600 : forall j : Nat, j < 45800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45600 45800 (Nat.le_add_right 45600 200) v4s3_chain_45400 v4s3_step_45600

theorem v4s3_chain_45800 : forall j : Nat, j < 46000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45800 46000 (Nat.le_add_right 45800 200) v4s3_chain_45600 v4s3_step_45800

theorem v4s3_chain_46000 : forall j : Nat, j < 46200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46000 46200 (Nat.le_add_right 46000 200) v4s3_chain_45800 v4s3_step_46000

theorem v4s3_chain_46200 : forall j : Nat, j < 46400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46200 46400 (Nat.le_add_right 46200 200) v4s3_chain_46000 v4s3_step_46200

theorem v4s3_chain_46400 : forall j : Nat, j < 46600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46400 46600 (Nat.le_add_right 46400 200) v4s3_chain_46200 v4s3_step_46400

theorem v4s3_chain_46600 : forall j : Nat, j < 46792 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46600 46792 (Nat.le_add_right 46600 192) v4s3_chain_46400 v4s3_step_46600

theorem F6s3_sound_true : F6s3_sound = true := by
  unfold F6s3_sound
  exact all_from_getD_forall (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 v4s3_chain_46600

end B5Q
