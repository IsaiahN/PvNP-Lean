import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixF6s3SndC5: the chunk decides for F6s3_sound_true, group 5.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4s3_chunk_40000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40000 + t) default)) = true := by decide

theorem v4s3_step_40000 : forall j : Nat, 40000 <= j -> j < 40200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40000 200 v4s3_chunk_40000

theorem v4s3_chunk_40200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40200 + t) default)) = true := by decide

theorem v4s3_step_40200 : forall j : Nat, 40200 <= j -> j < 40400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40200 200 v4s3_chunk_40200

theorem v4s3_chunk_40400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40400 + t) default)) = true := by decide

theorem v4s3_step_40400 : forall j : Nat, 40400 <= j -> j < 40600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40400 200 v4s3_chunk_40400

theorem v4s3_chunk_40600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40600 + t) default)) = true := by decide

theorem v4s3_step_40600 : forall j : Nat, 40600 <= j -> j < 40800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40600 200 v4s3_chunk_40600

theorem v4s3_chunk_40800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (40800 + t) default)) = true := by decide

theorem v4s3_step_40800 : forall j : Nat, 40800 <= j -> j < 41000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 40800 200 v4s3_chunk_40800

theorem v4s3_chunk_41000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41000 + t) default)) = true := by decide

theorem v4s3_step_41000 : forall j : Nat, 41000 <= j -> j < 41200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41000 200 v4s3_chunk_41000

theorem v4s3_chunk_41200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41200 + t) default)) = true := by decide

theorem v4s3_step_41200 : forall j : Nat, 41200 <= j -> j < 41400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41200 200 v4s3_chunk_41200

theorem v4s3_chunk_41400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41400 + t) default)) = true := by decide

theorem v4s3_step_41400 : forall j : Nat, 41400 <= j -> j < 41600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41400 200 v4s3_chunk_41400

theorem v4s3_chunk_41600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41600 + t) default)) = true := by decide

theorem v4s3_step_41600 : forall j : Nat, 41600 <= j -> j < 41800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41600 200 v4s3_chunk_41600

theorem v4s3_chunk_41800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (41800 + t) default)) = true := by decide

theorem v4s3_step_41800 : forall j : Nat, 41800 <= j -> j < 42000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 41800 200 v4s3_chunk_41800

theorem v4s3_chunk_42000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42000 + t) default)) = true := by decide

theorem v4s3_step_42000 : forall j : Nat, 42000 <= j -> j < 42200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42000 200 v4s3_chunk_42000

theorem v4s3_chunk_42200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42200 + t) default)) = true := by decide

theorem v4s3_step_42200 : forall j : Nat, 42200 <= j -> j < 42400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42200 200 v4s3_chunk_42200

theorem v4s3_chunk_42400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42400 + t) default)) = true := by decide

theorem v4s3_step_42400 : forall j : Nat, 42400 <= j -> j < 42600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42400 200 v4s3_chunk_42400

theorem v4s3_chunk_42600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42600 + t) default)) = true := by decide

theorem v4s3_step_42600 : forall j : Nat, 42600 <= j -> j < 42800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42600 200 v4s3_chunk_42600

theorem v4s3_chunk_42800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (42800 + t) default)) = true := by decide

theorem v4s3_step_42800 : forall j : Nat, 42800 <= j -> j < 43000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 42800 200 v4s3_chunk_42800

theorem v4s3_chunk_43000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43000 + t) default)) = true := by decide

theorem v4s3_step_43000 : forall j : Nat, 43000 <= j -> j < 43200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43000 200 v4s3_chunk_43000

theorem v4s3_chunk_43200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43200 + t) default)) = true := by decide

theorem v4s3_step_43200 : forall j : Nat, 43200 <= j -> j < 43400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43200 200 v4s3_chunk_43200

theorem v4s3_chunk_43400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43400 + t) default)) = true := by decide

theorem v4s3_step_43400 : forall j : Nat, 43400 <= j -> j < 43600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43400 200 v4s3_chunk_43400

theorem v4s3_chunk_43600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43600 + t) default)) = true := by decide

theorem v4s3_step_43600 : forall j : Nat, 43600 <= j -> j < 43800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43600 200 v4s3_chunk_43600

theorem v4s3_chunk_43800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (43800 + t) default)) = true := by decide

theorem v4s3_step_43800 : forall j : Nat, 43800 <= j -> j < 44000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 43800 200 v4s3_chunk_43800

theorem v4s3_chunk_44000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44000 + t) default)) = true := by decide

theorem v4s3_step_44000 : forall j : Nat, 44000 <= j -> j < 44200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44000 200 v4s3_chunk_44000

theorem v4s3_chunk_44200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44200 + t) default)) = true := by decide

theorem v4s3_step_44200 : forall j : Nat, 44200 <= j -> j < 44400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44200 200 v4s3_chunk_44200

theorem v4s3_chunk_44400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44400 + t) default)) = true := by decide

theorem v4s3_step_44400 : forall j : Nat, 44400 <= j -> j < 44600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44400 200 v4s3_chunk_44400

theorem v4s3_chunk_44600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44600 + t) default)) = true := by decide

theorem v4s3_step_44600 : forall j : Nat, 44600 <= j -> j < 44800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44600 200 v4s3_chunk_44600

theorem v4s3_chunk_44800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (44800 + t) default)) = true := by decide

theorem v4s3_step_44800 : forall j : Nat, 44800 <= j -> j < 45000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 44800 200 v4s3_chunk_44800

theorem v4s3_chunk_45000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45000 + t) default)) = true := by decide

theorem v4s3_step_45000 : forall j : Nat, 45000 <= j -> j < 45200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45000 200 v4s3_chunk_45000

theorem v4s3_chunk_45200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45200 + t) default)) = true := by decide

theorem v4s3_step_45200 : forall j : Nat, 45200 <= j -> j < 45400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45200 200 v4s3_chunk_45200

theorem v4s3_chunk_45400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45400 + t) default)) = true := by decide

theorem v4s3_step_45400 : forall j : Nat, 45400 <= j -> j < 45600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45400 200 v4s3_chunk_45400

theorem v4s3_chunk_45600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45600 + t) default)) = true := by decide

theorem v4s3_step_45600 : forall j : Nat, 45600 <= j -> j < 45800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45600 200 v4s3_chunk_45600

theorem v4s3_chunk_45800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (45800 + t) default)) = true := by decide

theorem v4s3_step_45800 : forall j : Nat, 45800 <= j -> j < 46000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 45800 200 v4s3_chunk_45800

theorem v4s3_chunk_46000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46000 + t) default)) = true := by decide

theorem v4s3_step_46000 : forall j : Nat, 46000 <= j -> j < 46200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46000 200 v4s3_chunk_46000

theorem v4s3_chunk_46200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46200 + t) default)) = true := by decide

theorem v4s3_step_46200 : forall j : Nat, 46200 <= j -> j < 46400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46200 200 v4s3_chunk_46200

theorem v4s3_chunk_46400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46400 + t) default)) = true := by decide

theorem v4s3_step_46400 : forall j : Nat, 46400 <= j -> j < 46600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46400 200 v4s3_chunk_46400

theorem v4s3_chunk_46600 : (List.range 192).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD (46600 + t) default)) = true := by decide

theorem v4s3_step_46600 : forall j : Nat, 46600 <= j -> j < 46792 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s3.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s3 46600 192 v4s3_chunk_46600

end B5Q
