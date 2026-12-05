import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixF6s3SndC3: the chunk decides for F6s3_sound_true, group 3.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4s3_chunk_24000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24000 + t) default)) = true := by decide

theorem v4s3_step_24000 : forall j : Nat, 24000 <= j -> j < 24200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24000 200 v4s3_chunk_24000

theorem v4s3_chunk_24200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24200 + t) default)) = true := by decide

theorem v4s3_step_24200 : forall j : Nat, 24200 <= j -> j < 24400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24200 200 v4s3_chunk_24200

theorem v4s3_chunk_24400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24400 + t) default)) = true := by decide

theorem v4s3_step_24400 : forall j : Nat, 24400 <= j -> j < 24600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24400 200 v4s3_chunk_24400

theorem v4s3_chunk_24600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24600 + t) default)) = true := by decide

theorem v4s3_step_24600 : forall j : Nat, 24600 <= j -> j < 24800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24600 200 v4s3_chunk_24600

theorem v4s3_chunk_24800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (24800 + t) default)) = true := by decide

theorem v4s3_step_24800 : forall j : Nat, 24800 <= j -> j < 25000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 24800 200 v4s3_chunk_24800

theorem v4s3_chunk_25000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25000 + t) default)) = true := by decide

theorem v4s3_step_25000 : forall j : Nat, 25000 <= j -> j < 25200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25000 200 v4s3_chunk_25000

theorem v4s3_chunk_25200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25200 + t) default)) = true := by decide

theorem v4s3_step_25200 : forall j : Nat, 25200 <= j -> j < 25400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25200 200 v4s3_chunk_25200

theorem v4s3_chunk_25400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25400 + t) default)) = true := by decide

theorem v4s3_step_25400 : forall j : Nat, 25400 <= j -> j < 25600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25400 200 v4s3_chunk_25400

theorem v4s3_chunk_25600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25600 + t) default)) = true := by decide

theorem v4s3_step_25600 : forall j : Nat, 25600 <= j -> j < 25800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25600 200 v4s3_chunk_25600

theorem v4s3_chunk_25800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (25800 + t) default)) = true := by decide

theorem v4s3_step_25800 : forall j : Nat, 25800 <= j -> j < 26000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 25800 200 v4s3_chunk_25800

theorem v4s3_chunk_26000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26000 + t) default)) = true := by decide

theorem v4s3_step_26000 : forall j : Nat, 26000 <= j -> j < 26200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26000 200 v4s3_chunk_26000

theorem v4s3_chunk_26200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26200 + t) default)) = true := by decide

theorem v4s3_step_26200 : forall j : Nat, 26200 <= j -> j < 26400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26200 200 v4s3_chunk_26200

theorem v4s3_chunk_26400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26400 + t) default)) = true := by decide

theorem v4s3_step_26400 : forall j : Nat, 26400 <= j -> j < 26600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26400 200 v4s3_chunk_26400

theorem v4s3_chunk_26600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26600 + t) default)) = true := by decide

theorem v4s3_step_26600 : forall j : Nat, 26600 <= j -> j < 26800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26600 200 v4s3_chunk_26600

theorem v4s3_chunk_26800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (26800 + t) default)) = true := by decide

theorem v4s3_step_26800 : forall j : Nat, 26800 <= j -> j < 27000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 26800 200 v4s3_chunk_26800

theorem v4s3_chunk_27000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27000 + t) default)) = true := by decide

theorem v4s3_step_27000 : forall j : Nat, 27000 <= j -> j < 27200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27000 200 v4s3_chunk_27000

theorem v4s3_chunk_27200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27200 + t) default)) = true := by decide

theorem v4s3_step_27200 : forall j : Nat, 27200 <= j -> j < 27400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27200 200 v4s3_chunk_27200

theorem v4s3_chunk_27400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27400 + t) default)) = true := by decide

theorem v4s3_step_27400 : forall j : Nat, 27400 <= j -> j < 27600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27400 200 v4s3_chunk_27400

theorem v4s3_chunk_27600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27600 + t) default)) = true := by decide

theorem v4s3_step_27600 : forall j : Nat, 27600 <= j -> j < 27800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27600 200 v4s3_chunk_27600

theorem v4s3_chunk_27800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (27800 + t) default)) = true := by decide

theorem v4s3_step_27800 : forall j : Nat, 27800 <= j -> j < 28000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 27800 200 v4s3_chunk_27800

theorem v4s3_chunk_28000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28000 + t) default)) = true := by decide

theorem v4s3_step_28000 : forall j : Nat, 28000 <= j -> j < 28200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28000 200 v4s3_chunk_28000

theorem v4s3_chunk_28200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28200 + t) default)) = true := by decide

theorem v4s3_step_28200 : forall j : Nat, 28200 <= j -> j < 28400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28200 200 v4s3_chunk_28200

theorem v4s3_chunk_28400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28400 + t) default)) = true := by decide

theorem v4s3_step_28400 : forall j : Nat, 28400 <= j -> j < 28600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28400 200 v4s3_chunk_28400

theorem v4s3_chunk_28600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28600 + t) default)) = true := by decide

theorem v4s3_step_28600 : forall j : Nat, 28600 <= j -> j < 28800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28600 200 v4s3_chunk_28600

theorem v4s3_chunk_28800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (28800 + t) default)) = true := by decide

theorem v4s3_step_28800 : forall j : Nat, 28800 <= j -> j < 29000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 28800 200 v4s3_chunk_28800

theorem v4s3_chunk_29000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29000 + t) default)) = true := by decide

theorem v4s3_step_29000 : forall j : Nat, 29000 <= j -> j < 29200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29000 200 v4s3_chunk_29000

theorem v4s3_chunk_29200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29200 + t) default)) = true := by decide

theorem v4s3_step_29200 : forall j : Nat, 29200 <= j -> j < 29400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29200 200 v4s3_chunk_29200

theorem v4s3_chunk_29400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29400 + t) default)) = true := by decide

theorem v4s3_step_29400 : forall j : Nat, 29400 <= j -> j < 29600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29400 200 v4s3_chunk_29400

theorem v4s3_chunk_29600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29600 + t) default)) = true := by decide

theorem v4s3_step_29600 : forall j : Nat, 29600 <= j -> j < 29800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29600 200 v4s3_chunk_29600

theorem v4s3_chunk_29800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (29800 + t) default)) = true := by decide

theorem v4s3_step_29800 : forall j : Nat, 29800 <= j -> j < 30000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 29800 200 v4s3_chunk_29800

theorem v4s3_chunk_30000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30000 + t) default)) = true := by decide

theorem v4s3_step_30000 : forall j : Nat, 30000 <= j -> j < 30200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30000 200 v4s3_chunk_30000

theorem v4s3_chunk_30200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30200 + t) default)) = true := by decide

theorem v4s3_step_30200 : forall j : Nat, 30200 <= j -> j < 30400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30200 200 v4s3_chunk_30200

theorem v4s3_chunk_30400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30400 + t) default)) = true := by decide

theorem v4s3_step_30400 : forall j : Nat, 30400 <= j -> j < 30600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30400 200 v4s3_chunk_30400

theorem v4s3_chunk_30600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30600 + t) default)) = true := by decide

theorem v4s3_step_30600 : forall j : Nat, 30600 <= j -> j < 30800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30600 200 v4s3_chunk_30600

theorem v4s3_chunk_30800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (30800 + t) default)) = true := by decide

theorem v4s3_step_30800 : forall j : Nat, 30800 <= j -> j < 31000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 30800 200 v4s3_chunk_30800

theorem v4s3_chunk_31000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31000 + t) default)) = true := by decide

theorem v4s3_step_31000 : forall j : Nat, 31000 <= j -> j < 31200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31000 200 v4s3_chunk_31000

theorem v4s3_chunk_31200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31200 + t) default)) = true := by decide

theorem v4s3_step_31200 : forall j : Nat, 31200 <= j -> j < 31400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31200 200 v4s3_chunk_31200

theorem v4s3_chunk_31400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31400 + t) default)) = true := by decide

theorem v4s3_step_31400 : forall j : Nat, 31400 <= j -> j < 31600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31400 200 v4s3_chunk_31400

theorem v4s3_chunk_31600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31600 + t) default)) = true := by decide

theorem v4s3_step_31600 : forall j : Nat, 31600 <= j -> j < 31800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31600 200 v4s3_chunk_31600

theorem v4s3_chunk_31800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (31800 + t) default)) = true := by decide

theorem v4s3_step_31800 : forall j : Nat, 31800 <= j -> j < 32000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 31800 200 v4s3_chunk_31800

end B5Q
