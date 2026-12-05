import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixRestSigC0: the chunk decides for restSigOk6s2_true, group 0.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4rs_chunk_0 : ((restData6s2.drop 0).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_250 : ((restData6s2.drop 250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_500 : ((restData6s2.drop 500).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_750 : ((restData6s2.drop 750).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_1000 : ((restData6s2.drop 1000).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_1250 : ((restData6s2.drop 1250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_1500 : ((restData6s2.drop 1500).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_1750 : ((restData6s2.drop 1750).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_2000 : ((restData6s2.drop 2000).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_2250 : ((restData6s2.drop 2250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_2500 : ((restData6s2.drop 2500).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_2750 : ((restData6s2.drop 2750).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_3000 : ((restData6s2.drop 3000).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_3250 : ((restData6s2.drop 3250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_3500 : ((restData6s2.drop 3500).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_3750 : ((restData6s2.drop 3750).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_4000 : ((restData6s2.drop 4000).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_4250 : ((restData6s2.drop 4250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_4500 : ((restData6s2.drop 4500).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_4750 : ((restData6s2.drop 4750).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_5000 : ((restData6s2.drop 5000).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_5250 : ((restData6s2.drop 5250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_5500 : ((restData6s2.drop 5500).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_5750 : ((restData6s2.drop 5750).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_6000 : ((restData6s2.drop 6000).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_6250 : ((restData6s2.drop 6250).take 250).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

theorem v4rs_chunk_6500 : ((restData6s2.drop 6500).take 247).all (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) && ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) && ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) && ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) && ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) && (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true := by decide

end B5Q
