import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3SndC0
import LeanReceipts.B5QFixF6s3SndC1
import LeanReceipts.B5QFixF6s3SndC2
import LeanReceipts.B5QFixF6s3SndC3
import LeanReceipts.B5QFixF6s3SndC4
import LeanReceipts.B5QFixF6s3SndC5
import LeanReceipts.B5QFixF6s3SndQ4

-- B5QFixF6s3SndQ3: the quarter-3 thread (9 chunks, a in [5400, 7200)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3q3_chain_7000 : ((Fpairs6s3.drop 7000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 7000 200 v4s3_chunk_7000 v4s3q4_chain_7200

theorem v4s3q3_chain_6800 : ((Fpairs6s3.drop 6800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6800 200 v4s3_chunk_6800 v4s3q3_chain_7000

theorem v4s3q3_chain_6600 : ((Fpairs6s3.drop 6600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6600 200 v4s3_chunk_6600 v4s3q3_chain_6800

theorem v4s3q3_chain_6400 : ((Fpairs6s3.drop 6400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6400 200 v4s3_chunk_6400 v4s3q3_chain_6600

theorem v4s3q3_chain_6200 : ((Fpairs6s3.drop 6200).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6200 200 v4s3_chunk_6200 v4s3q3_chain_6400

theorem v4s3q3_chain_6000 : ((Fpairs6s3.drop 6000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6000 200 v4s3_chunk_6000 v4s3q3_chain_6200

theorem v4s3q3_chain_5800 : ((Fpairs6s3.drop 5800).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5800 200 v4s3_chunk_5800 v4s3q3_chain_6000

theorem v4s3q3_chain_5600 : ((Fpairs6s3.drop 5600).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5600 200 v4s3_chunk_5600 v4s3q3_chain_5800

theorem v4s3q3_chain_5400 : ((Fpairs6s3.drop 5400).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5400 200 v4s3_chunk_5400 v4s3q3_chain_5600

end B5Q
