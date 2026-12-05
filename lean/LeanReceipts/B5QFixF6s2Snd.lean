import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

import LeanReceipts.B5QFixF6s2SndC0

-- B5QFixF6s2Snd: the forall_trans chain over the chunk groups (light:
-- every chunk decide is supplied by the imported group files).

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4s2_base : forall j : Nat, j < 0 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

theorem v4s2_chain_0 : forall j : Nat, j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 0 200 (Nat.le_add_right 0 200) v4s2_base v4s2_step_0

theorem v4s2_chain_200 : forall j : Nat, j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 200 400 (Nat.le_add_right 200 200) v4s2_chain_0 v4s2_step_200

theorem v4s2_chain_400 : forall j : Nat, j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 400 600 (Nat.le_add_right 400 200) v4s2_chain_200 v4s2_step_400

theorem v4s2_chain_600 : forall j : Nat, j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 600 800 (Nat.le_add_right 600 200) v4s2_chain_400 v4s2_step_600

theorem v4s2_chain_800 : forall j : Nat, j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 800 1000 (Nat.le_add_right 800 200) v4s2_chain_600 v4s2_step_800

theorem v4s2_chain_1000 : forall j : Nat, j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1000 1200 (Nat.le_add_right 1000 200) v4s2_chain_800 v4s2_step_1000

theorem v4s2_chain_1200 : forall j : Nat, j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1200 1400 (Nat.le_add_right 1200 200) v4s2_chain_1000 v4s2_step_1200

theorem v4s2_chain_1400 : forall j : Nat, j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1400 1600 (Nat.le_add_right 1400 200) v4s2_chain_1200 v4s2_step_1400

theorem v4s2_chain_1600 : forall j : Nat, j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1600 1800 (Nat.le_add_right 1600 200) v4s2_chain_1400 v4s2_step_1600

theorem v4s2_chain_1800 : forall j : Nat, j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1800 2000 (Nat.le_add_right 1800 200) v4s2_chain_1600 v4s2_step_1800

theorem v4s2_chain_2000 : forall j : Nat, j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2000 2200 (Nat.le_add_right 2000 200) v4s2_chain_1800 v4s2_step_2000

theorem v4s2_chain_2200 : forall j : Nat, j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2200 2400 (Nat.le_add_right 2200 200) v4s2_chain_2000 v4s2_step_2200

theorem v4s2_chain_2400 : forall j : Nat, j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2400 2600 (Nat.le_add_right 2400 200) v4s2_chain_2200 v4s2_step_2400

theorem v4s2_chain_2600 : forall j : Nat, j < 2716 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2600 2716 (Nat.le_add_right 2600 116) v4s2_chain_2400 v4s2_step_2600

theorem F6s2_sound_true : F6s2_sound = true := by
  unfold F6s2_sound
  exact all_from_getD_forall (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 v4s2_chain_2600

end B5Q
