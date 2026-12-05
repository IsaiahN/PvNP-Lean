import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3SndC0
import LeanReceipts.B5QFixF6s3SndC1
import LeanReceipts.B5QFixF6s3SndC2
import LeanReceipts.B5QFixF6s3SndC3
import LeanReceipts.B5QFixF6s3SndC4
import LeanReceipts.B5QFixF6s3SndC5

-- B5QFixF6s3SndB: the tail threads (the head/tail split at 23400).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3b_chain_46600 : ((Fpairs6s3.drop 46600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by decide

theorem v4s3b_chain_46400 : ((Fpairs6s3.drop 46400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 46400 200 v4s3_chunk_46400 v4s3b_chain_46600

theorem v4s3b_chain_46200 : ((Fpairs6s3.drop 46200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 46200 200 v4s3_chunk_46200 v4s3b_chain_46400

theorem v4s3b_chain_46000 : ((Fpairs6s3.drop 46000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 46000 200 v4s3_chunk_46000 v4s3b_chain_46200

theorem v4s3b_chain_45800 : ((Fpairs6s3.drop 45800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 45800 200 v4s3_chunk_45800 v4s3b_chain_46000

theorem v4s3b_chain_45600 : ((Fpairs6s3.drop 45600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 45600 200 v4s3_chunk_45600 v4s3b_chain_45800

theorem v4s3b_chain_45400 : ((Fpairs6s3.drop 45400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 45400 200 v4s3_chunk_45400 v4s3b_chain_45600

theorem v4s3b_chain_45200 : ((Fpairs6s3.drop 45200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 45200 200 v4s3_chunk_45200 v4s3b_chain_45400

theorem v4s3b_chain_45000 : ((Fpairs6s3.drop 45000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 45000 200 v4s3_chunk_45000 v4s3b_chain_45200

theorem v4s3b_chain_44800 : ((Fpairs6s3.drop 44800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 44800 200 v4s3_chunk_44800 v4s3b_chain_45000

theorem v4s3b_chain_44600 : ((Fpairs6s3.drop 44600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 44600 200 v4s3_chunk_44600 v4s3b_chain_44800

theorem v4s3b_chain_44400 : ((Fpairs6s3.drop 44400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 44400 200 v4s3_chunk_44400 v4s3b_chain_44600

theorem v4s3b_chain_44200 : ((Fpairs6s3.drop 44200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 44200 200 v4s3_chunk_44200 v4s3b_chain_44400

theorem v4s3b_chain_44000 : ((Fpairs6s3.drop 44000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 44000 200 v4s3_chunk_44000 v4s3b_chain_44200

theorem v4s3b_chain_43800 : ((Fpairs6s3.drop 43800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43800 200 v4s3_chunk_43800 v4s3b_chain_44000

theorem v4s3b_chain_43600 : ((Fpairs6s3.drop 43600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43600 200 v4s3_chunk_43600 v4s3b_chain_43800

theorem v4s3b_chain_43400 : ((Fpairs6s3.drop 43400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43400 200 v4s3_chunk_43400 v4s3b_chain_43600

theorem v4s3b_chain_43200 : ((Fpairs6s3.drop 43200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43200 200 v4s3_chunk_43200 v4s3b_chain_43400

theorem v4s3b_chain_43000 : ((Fpairs6s3.drop 43000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43000 200 v4s3_chunk_43000 v4s3b_chain_43200

theorem v4s3b_chain_42800 : ((Fpairs6s3.drop 42800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42800 200 v4s3_chunk_42800 v4s3b_chain_43000

theorem v4s3b_chain_42600 : ((Fpairs6s3.drop 42600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42600 200 v4s3_chunk_42600 v4s3b_chain_42800

theorem v4s3b_chain_42400 : ((Fpairs6s3.drop 42400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42400 200 v4s3_chunk_42400 v4s3b_chain_42600

theorem v4s3b_chain_42200 : ((Fpairs6s3.drop 42200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42200 200 v4s3_chunk_42200 v4s3b_chain_42400

theorem v4s3b_chain_42000 : ((Fpairs6s3.drop 42000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42000 200 v4s3_chunk_42000 v4s3b_chain_42200

theorem v4s3b_chain_41800 : ((Fpairs6s3.drop 41800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41800 200 v4s3_chunk_41800 v4s3b_chain_42000

theorem v4s3b_chain_41600 : ((Fpairs6s3.drop 41600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41600 200 v4s3_chunk_41600 v4s3b_chain_41800

theorem v4s3b_chain_41400 : ((Fpairs6s3.drop 41400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41400 200 v4s3_chunk_41400 v4s3b_chain_41600

theorem v4s3b_chain_41200 : ((Fpairs6s3.drop 41200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41200 200 v4s3_chunk_41200 v4s3b_chain_41400

theorem v4s3b_chain_41000 : ((Fpairs6s3.drop 41000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41000 200 v4s3_chunk_41000 v4s3b_chain_41200

theorem v4s3b_chain_40800 : ((Fpairs6s3.drop 40800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40800 200 v4s3_chunk_40800 v4s3b_chain_41000

theorem v4s3b_chain_40600 : ((Fpairs6s3.drop 40600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40600 200 v4s3_chunk_40600 v4s3b_chain_40800

theorem v4s3b_chain_40400 : ((Fpairs6s3.drop 40400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40400 200 v4s3_chunk_40400 v4s3b_chain_40600

theorem v4s3b_chain_40200 : ((Fpairs6s3.drop 40200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40200 200 v4s3_chunk_40200 v4s3b_chain_40400

theorem v4s3b_chain_40000 : ((Fpairs6s3.drop 40000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40000 200 v4s3_chunk_40000 v4s3b_chain_40200

theorem v4s3b_chain_39800 : ((Fpairs6s3.drop 39800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39800 200 v4s3_chunk_39800 v4s3b_chain_40000

theorem v4s3b_chain_39600 : ((Fpairs6s3.drop 39600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39600 200 v4s3_chunk_39600 v4s3b_chain_39800

theorem v4s3b_chain_39400 : ((Fpairs6s3.drop 39400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39400 200 v4s3_chunk_39400 v4s3b_chain_39600

theorem v4s3b_chain_39200 : ((Fpairs6s3.drop 39200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39200 200 v4s3_chunk_39200 v4s3b_chain_39400

theorem v4s3b_chain_39000 : ((Fpairs6s3.drop 39000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39000 200 v4s3_chunk_39000 v4s3b_chain_39200

theorem v4s3b_chain_38800 : ((Fpairs6s3.drop 38800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38800 200 v4s3_chunk_38800 v4s3b_chain_39000

theorem v4s3b_chain_38600 : ((Fpairs6s3.drop 38600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38600 200 v4s3_chunk_38600 v4s3b_chain_38800

theorem v4s3b_chain_38400 : ((Fpairs6s3.drop 38400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38400 200 v4s3_chunk_38400 v4s3b_chain_38600

theorem v4s3b_chain_38200 : ((Fpairs6s3.drop 38200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38200 200 v4s3_chunk_38200 v4s3b_chain_38400

theorem v4s3b_chain_38000 : ((Fpairs6s3.drop 38000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38000 200 v4s3_chunk_38000 v4s3b_chain_38200

theorem v4s3b_chain_37800 : ((Fpairs6s3.drop 37800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37800 200 v4s3_chunk_37800 v4s3b_chain_38000

theorem v4s3b_chain_37600 : ((Fpairs6s3.drop 37600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37600 200 v4s3_chunk_37600 v4s3b_chain_37800

theorem v4s3b_chain_37400 : ((Fpairs6s3.drop 37400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37400 200 v4s3_chunk_37400 v4s3b_chain_37600

theorem v4s3b_chain_37200 : ((Fpairs6s3.drop 37200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37200 200 v4s3_chunk_37200 v4s3b_chain_37400

theorem v4s3b_chain_37000 : ((Fpairs6s3.drop 37000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37000 200 v4s3_chunk_37000 v4s3b_chain_37200

theorem v4s3b_chain_36800 : ((Fpairs6s3.drop 36800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36800 200 v4s3_chunk_36800 v4s3b_chain_37000

theorem v4s3b_chain_36600 : ((Fpairs6s3.drop 36600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36600 200 v4s3_chunk_36600 v4s3b_chain_36800

theorem v4s3b_chain_36400 : ((Fpairs6s3.drop 36400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36400 200 v4s3_chunk_36400 v4s3b_chain_36600

theorem v4s3b_chain_36200 : ((Fpairs6s3.drop 36200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36200 200 v4s3_chunk_36200 v4s3b_chain_36400

theorem v4s3b_chain_36000 : ((Fpairs6s3.drop 36000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36000 200 v4s3_chunk_36000 v4s3b_chain_36200

theorem v4s3b_chain_35800 : ((Fpairs6s3.drop 35800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 35800 200 v4s3_chunk_35800 v4s3b_chain_36000

theorem v4s3b_chain_35600 : ((Fpairs6s3.drop 35600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 35600 200 v4s3_chunk_35600 v4s3b_chain_35800

theorem v4s3b_chain_35400 : ((Fpairs6s3.drop 35400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 35400 200 v4s3_chunk_35400 v4s3b_chain_35600

theorem v4s3b_chain_35200 : ((Fpairs6s3.drop 35200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 35200 200 v4s3_chunk_35200 v4s3b_chain_35400

theorem v4s3b_chain_35000 : ((Fpairs6s3.drop 35000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 35000 200 v4s3_chunk_35000 v4s3b_chain_35200

theorem v4s3b_chain_34800 : ((Fpairs6s3.drop 34800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 34800 200 v4s3_chunk_34800 v4s3b_chain_35000

theorem v4s3b_chain_34600 : ((Fpairs6s3.drop 34600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 34600 200 v4s3_chunk_34600 v4s3b_chain_34800

theorem v4s3b_chain_34400 : ((Fpairs6s3.drop 34400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 34400 200 v4s3_chunk_34400 v4s3b_chain_34600

theorem v4s3b_chain_34200 : ((Fpairs6s3.drop 34200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 34200 200 v4s3_chunk_34200 v4s3b_chain_34400

theorem v4s3b_chain_34000 : ((Fpairs6s3.drop 34000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 34000 200 v4s3_chunk_34000 v4s3b_chain_34200

theorem v4s3b_chain_33800 : ((Fpairs6s3.drop 33800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33800 200 v4s3_chunk_33800 v4s3b_chain_34000

theorem v4s3b_chain_33600 : ((Fpairs6s3.drop 33600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33600 200 v4s3_chunk_33600 v4s3b_chain_33800

theorem v4s3b_chain_33400 : ((Fpairs6s3.drop 33400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33400 200 v4s3_chunk_33400 v4s3b_chain_33600

theorem v4s3b_chain_33200 : ((Fpairs6s3.drop 33200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33200 200 v4s3_chunk_33200 v4s3b_chain_33400

theorem v4s3b_chain_33000 : ((Fpairs6s3.drop 33000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33000 200 v4s3_chunk_33000 v4s3b_chain_33200

theorem v4s3b_chain_32800 : ((Fpairs6s3.drop 32800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32800 200 v4s3_chunk_32800 v4s3b_chain_33000

theorem v4s3b_chain_32600 : ((Fpairs6s3.drop 32600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32600 200 v4s3_chunk_32600 v4s3b_chain_32800

theorem v4s3b_chain_32400 : ((Fpairs6s3.drop 32400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32400 200 v4s3_chunk_32400 v4s3b_chain_32600

theorem v4s3b_chain_32200 : ((Fpairs6s3.drop 32200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32200 200 v4s3_chunk_32200 v4s3b_chain_32400

theorem v4s3b_chain_32000 : ((Fpairs6s3.drop 32000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32000 200 v4s3_chunk_32000 v4s3b_chain_32200

theorem v4s3b_chain_31800 : ((Fpairs6s3.drop 31800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31800 200 v4s3_chunk_31800 v4s3b_chain_32000

theorem v4s3b_chain_31600 : ((Fpairs6s3.drop 31600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31600 200 v4s3_chunk_31600 v4s3b_chain_31800

theorem v4s3b_chain_31400 : ((Fpairs6s3.drop 31400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31400 200 v4s3_chunk_31400 v4s3b_chain_31600

theorem v4s3b_chain_31200 : ((Fpairs6s3.drop 31200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31200 200 v4s3_chunk_31200 v4s3b_chain_31400

theorem v4s3b_chain_31000 : ((Fpairs6s3.drop 31000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31000 200 v4s3_chunk_31000 v4s3b_chain_31200

theorem v4s3b_chain_30800 : ((Fpairs6s3.drop 30800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30800 200 v4s3_chunk_30800 v4s3b_chain_31000

theorem v4s3b_chain_30600 : ((Fpairs6s3.drop 30600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30600 200 v4s3_chunk_30600 v4s3b_chain_30800

theorem v4s3b_chain_30400 : ((Fpairs6s3.drop 30400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30400 200 v4s3_chunk_30400 v4s3b_chain_30600

theorem v4s3b_chain_30200 : ((Fpairs6s3.drop 30200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30200 200 v4s3_chunk_30200 v4s3b_chain_30400

theorem v4s3b_chain_30000 : ((Fpairs6s3.drop 30000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30000 200 v4s3_chunk_30000 v4s3b_chain_30200

theorem v4s3b_chain_29800 : ((Fpairs6s3.drop 29800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29800 200 v4s3_chunk_29800 v4s3b_chain_30000

theorem v4s3b_chain_29600 : ((Fpairs6s3.drop 29600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29600 200 v4s3_chunk_29600 v4s3b_chain_29800

theorem v4s3b_chain_29400 : ((Fpairs6s3.drop 29400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29400 200 v4s3_chunk_29400 v4s3b_chain_29600

theorem v4s3b_chain_29200 : ((Fpairs6s3.drop 29200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29200 200 v4s3_chunk_29200 v4s3b_chain_29400

theorem v4s3b_chain_29000 : ((Fpairs6s3.drop 29000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29000 200 v4s3_chunk_29000 v4s3b_chain_29200

theorem v4s3b_chain_28800 : ((Fpairs6s3.drop 28800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28800 200 v4s3_chunk_28800 v4s3b_chain_29000

theorem v4s3b_chain_28600 : ((Fpairs6s3.drop 28600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28600 200 v4s3_chunk_28600 v4s3b_chain_28800

theorem v4s3b_chain_28400 : ((Fpairs6s3.drop 28400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28400 200 v4s3_chunk_28400 v4s3b_chain_28600

theorem v4s3b_chain_28200 : ((Fpairs6s3.drop 28200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28200 200 v4s3_chunk_28200 v4s3b_chain_28400

theorem v4s3b_chain_28000 : ((Fpairs6s3.drop 28000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28000 200 v4s3_chunk_28000 v4s3b_chain_28200

theorem v4s3b_chain_27800 : ((Fpairs6s3.drop 27800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27800 200 v4s3_chunk_27800 v4s3b_chain_28000

theorem v4s3b_chain_27600 : ((Fpairs6s3.drop 27600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27600 200 v4s3_chunk_27600 v4s3b_chain_27800

theorem v4s3b_chain_27400 : ((Fpairs6s3.drop 27400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27400 200 v4s3_chunk_27400 v4s3b_chain_27600

theorem v4s3b_chain_27200 : ((Fpairs6s3.drop 27200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27200 200 v4s3_chunk_27200 v4s3b_chain_27400

theorem v4s3b_chain_27000 : ((Fpairs6s3.drop 27000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27000 200 v4s3_chunk_27000 v4s3b_chain_27200

theorem v4s3b_chain_26800 : ((Fpairs6s3.drop 26800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26800 200 v4s3_chunk_26800 v4s3b_chain_27000

theorem v4s3b_chain_26600 : ((Fpairs6s3.drop 26600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26600 200 v4s3_chunk_26600 v4s3b_chain_26800

theorem v4s3b_chain_26400 : ((Fpairs6s3.drop 26400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26400 200 v4s3_chunk_26400 v4s3b_chain_26600

theorem v4s3b_chain_26200 : ((Fpairs6s3.drop 26200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26200 200 v4s3_chunk_26200 v4s3b_chain_26400

theorem v4s3b_chain_26000 : ((Fpairs6s3.drop 26000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26000 200 v4s3_chunk_26000 v4s3b_chain_26200

theorem v4s3b_chain_25800 : ((Fpairs6s3.drop 25800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25800 200 v4s3_chunk_25800 v4s3b_chain_26000

theorem v4s3b_chain_25600 : ((Fpairs6s3.drop 25600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25600 200 v4s3_chunk_25600 v4s3b_chain_25800

theorem v4s3b_chain_25400 : ((Fpairs6s3.drop 25400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25400 200 v4s3_chunk_25400 v4s3b_chain_25600

theorem v4s3b_chain_25200 : ((Fpairs6s3.drop 25200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25200 200 v4s3_chunk_25200 v4s3b_chain_25400

theorem v4s3b_chain_25000 : ((Fpairs6s3.drop 25000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25000 200 v4s3_chunk_25000 v4s3b_chain_25200

theorem v4s3b_chain_24800 : ((Fpairs6s3.drop 24800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24800 200 v4s3_chunk_24800 v4s3b_chain_25000

theorem v4s3b_chain_24600 : ((Fpairs6s3.drop 24600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24600 200 v4s3_chunk_24600 v4s3b_chain_24800

theorem v4s3b_chain_24400 : ((Fpairs6s3.drop 24400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24400 200 v4s3_chunk_24400 v4s3b_chain_24600

theorem v4s3b_chain_24200 : ((Fpairs6s3.drop 24200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24200 200 v4s3_chunk_24200 v4s3b_chain_24400

theorem v4s3b_chain_24000 : ((Fpairs6s3.drop 24000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24000 200 v4s3_chunk_24000 v4s3b_chain_24200

theorem v4s3b_chain_23800 : ((Fpairs6s3.drop 23800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23800 200 v4s3_chunk_23800 v4s3b_chain_24000

theorem v4s3b_chain_23600 : ((Fpairs6s3.drop 23600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23600 200 v4s3_chunk_23600 v4s3b_chain_23800

theorem v4s3b_chain_23400 : ((Fpairs6s3.drop 23400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23400 200 v4s3_chunk_23400 v4s3b_chain_23600

end B5Q
