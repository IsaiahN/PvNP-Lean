import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QTakeSplit

import LeanReceipts.B5QFixF6s3SndT0
import LeanReceipts.B5QFixF6s3SndT1
import LeanReceipts.B5QFixF6s3SndT2
import LeanReceipts.B5QFixF6s3SndT3
import LeanReceipts.B5QFixF6s3SndT4
import LeanReceipts.B5QFixF6s3SndT5
import LeanReceipts.B5QFixF6s3SndT6
import LeanReceipts.B5QFixF6s3SndT7
import LeanReceipts.B5QFixF6s3SndT8
import LeanReceipts.B5QFixF6s3SndT9
import LeanReceipts.B5QFixF6s3SndT10
import LeanReceipts.B5QFixF6s3SndT11
import LeanReceipts.B5QFixF6s3SndT12
import LeanReceipts.B5QFixF6s3SndT13
import LeanReceipts.B5QFixF6s3SndT14
import LeanReceipts.B5QFixF6s3SndT15
import LeanReceipts.B5QFixF6s3SndT16
import LeanReceipts.B5QFixF6s3SndT17
import LeanReceipts.B5QFixF6s3SndT18
import LeanReceipts.B5QFixF6s3SndT19
import LeanReceipts.B5QFixF6s3SndT20
import LeanReceipts.B5QFixF6s3SndT21
import LeanReceipts.B5QFixF6s3SndT22
import LeanReceipts.B5QFixF6s3SndT23

-- B5QFixF6s3Snd: the flat composition of the 24 take-products
-- (24 theorems, the quadratic law bounded).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3vac : ((Fpairs6s3.drop 46792).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := rfl

theorem v4s3s_23 : ((Fpairs6s3.drop 46000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 46000 792 v4s3t23_46000 v4s3vac

theorem v4s3s_22 : ((Fpairs6s3.drop 44000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 44000 2000 v4s3t22_44000 v4s3s_23

theorem v4s3s_21 : ((Fpairs6s3.drop 42000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42000 2000 v4s3t21_42000 v4s3s_22

theorem v4s3s_20 : ((Fpairs6s3.drop 40000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40000 2000 v4s3t20_40000 v4s3s_21

theorem v4s3s_19 : ((Fpairs6s3.drop 38000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38000 2000 v4s3t19_38000 v4s3s_20

theorem v4s3s_18 : ((Fpairs6s3.drop 36000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36000 2000 v4s3t18_36000 v4s3s_19

theorem v4s3s_17 : ((Fpairs6s3.drop 34000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 34000 2000 v4s3t17_34000 v4s3s_18

theorem v4s3s_16 : ((Fpairs6s3.drop 32000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32000 2000 v4s3t16_32000 v4s3s_17

theorem v4s3s_15 : ((Fpairs6s3.drop 30000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30000 2000 v4s3t15_30000 v4s3s_16

theorem v4s3s_14 : ((Fpairs6s3.drop 28000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28000 2000 v4s3t14_28000 v4s3s_15

theorem v4s3s_13 : ((Fpairs6s3.drop 26000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26000 2000 v4s3t13_26000 v4s3s_14

theorem v4s3s_12 : ((Fpairs6s3.drop 24000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24000 2000 v4s3t12_24000 v4s3s_13

theorem v4s3s_11 : ((Fpairs6s3.drop 22000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 22000 2000 v4s3t11_22000 v4s3s_12

theorem v4s3s_10 : ((Fpairs6s3.drop 20000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 20000 2000 v4s3t10_20000 v4s3s_11

theorem v4s3s_9 : ((Fpairs6s3.drop 18000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 18000 2000 v4s3t9_18000 v4s3s_10

theorem v4s3s_8 : ((Fpairs6s3.drop 16000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 16000 2000 v4s3t8_16000 v4s3s_9

theorem v4s3s_7 : ((Fpairs6s3.drop 14000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 14000 2000 v4s3t7_14000 v4s3s_8

theorem v4s3s_6 : ((Fpairs6s3.drop 12000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 12000 2000 v4s3t6_12000 v4s3s_7

theorem v4s3s_5 : ((Fpairs6s3.drop 10000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 10000 2000 v4s3t5_10000 v4s3s_6

theorem v4s3s_4 : ((Fpairs6s3.drop 8000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 8000 2000 v4s3t4_8000 v4s3s_5

theorem v4s3s_3 : ((Fpairs6s3.drop 6000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6000 2000 v4s3t3_6000 v4s3s_4

theorem v4s3s_2 : ((Fpairs6s3.drop 4000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 4000 2000 v4s3t2_4000 v4s3s_3

theorem v4s3s_1 : ((Fpairs6s3.drop 2000).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 2000 2000 v4s3t1_2000 v4s3s_2

theorem v4s3s_0 : ((Fpairs6s3.drop 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))) = true := by
  exact take_append_all_split (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 0 2000 v4s3t0_0 v4s3s_1

theorem F6s3_sound_true : F6s3_sound = true := v4s3s_0

end B5Q
