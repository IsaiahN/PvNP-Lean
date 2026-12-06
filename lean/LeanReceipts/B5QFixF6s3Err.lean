import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QTakeSplit

import LeanReceipts.B5QFixF6s3ErrT0
import LeanReceipts.B5QFixF6s3ErrT1
import LeanReceipts.B5QFixF6s3ErrT2
import LeanReceipts.B5QFixF6s3ErrT3
import LeanReceipts.B5QFixF6s3ErrT4
import LeanReceipts.B5QFixF6s3ErrT5
import LeanReceipts.B5QFixF6s3ErrT6
import LeanReceipts.B5QFixF6s3ErrT7
import LeanReceipts.B5QFixF6s3ErrT8
import LeanReceipts.B5QFixF6s3ErrT9
import LeanReceipts.B5QFixF6s3ErrT10
import LeanReceipts.B5QFixF6s3ErrT11
import LeanReceipts.B5QFixF6s3ErrT12
import LeanReceipts.B5QFixF6s3ErrT13
import LeanReceipts.B5QFixF6s3ErrT14
import LeanReceipts.B5QFixF6s3ErrT15
import LeanReceipts.B5QFixF6s3ErrT16
import LeanReceipts.B5QFixF6s3ErrT17
import LeanReceipts.B5QFixF6s3ErrT18
import LeanReceipts.B5QFixF6s3ErrT19
import LeanReceipts.B5QFixF6s3ErrT20
import LeanReceipts.B5QFixF6s3ErrT21
import LeanReceipts.B5QFixF6s3ErrT22
import LeanReceipts.B5QFixF6s3ErrT23

-- B5QFixF6s3Err: the flat composition of the 24 take-products
-- (24 theorems, the quadratic law bounded).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3vac : ((Fpairs6s3.drop 46792).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := rfl

theorem v4e3s_23 : ((Fpairs6s3.drop 46000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46000 792 v4e3t23_46000 v4e3vac

theorem v4e3s_22 : ((Fpairs6s3.drop 44000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44000 2000 v4e3t22_44000 v4e3s_23

theorem v4e3s_21 : ((Fpairs6s3.drop 42000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42000 2000 v4e3t21_42000 v4e3s_22

theorem v4e3s_20 : ((Fpairs6s3.drop 40000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40000 2000 v4e3t20_40000 v4e3s_21

theorem v4e3s_19 : ((Fpairs6s3.drop 38000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38000 2000 v4e3t19_38000 v4e3s_20

theorem v4e3s_18 : ((Fpairs6s3.drop 36000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 36000 2000 v4e3t18_36000 v4e3s_19

theorem v4e3s_17 : ((Fpairs6s3.drop 34000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34000 2000 v4e3t17_34000 v4e3s_18

theorem v4e3s_16 : ((Fpairs6s3.drop 32000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 32000 2000 v4e3t16_32000 v4e3s_17

theorem v4e3s_15 : ((Fpairs6s3.drop 30000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 30000 2000 v4e3t15_30000 v4e3s_16

theorem v4e3s_14 : ((Fpairs6s3.drop 28000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28000 2000 v4e3t14_28000 v4e3s_15

theorem v4e3s_13 : ((Fpairs6s3.drop 26000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26000 2000 v4e3t13_26000 v4e3s_14

theorem v4e3s_12 : ((Fpairs6s3.drop 24000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24000 2000 v4e3t12_24000 v4e3s_13

theorem v4e3s_11 : ((Fpairs6s3.drop 22000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22000 2000 v4e3t11_22000 v4e3s_12

theorem v4e3s_10 : ((Fpairs6s3.drop 20000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20000 2000 v4e3t10_20000 v4e3s_11

theorem v4e3s_9 : ((Fpairs6s3.drop 18000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18000 2000 v4e3t9_18000 v4e3s_10

theorem v4e3s_8 : ((Fpairs6s3.drop 16000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16000 2000 v4e3t8_16000 v4e3s_9

theorem v4e3s_7 : ((Fpairs6s3.drop 14000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 14000 2000 v4e3t7_14000 v4e3s_8

theorem v4e3s_6 : ((Fpairs6s3.drop 12000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 12000 2000 v4e3t6_12000 v4e3s_7

theorem v4e3s_5 : ((Fpairs6s3.drop 10000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10000 2000 v4e3t5_10000 v4e3s_6

theorem v4e3s_4 : ((Fpairs6s3.drop 8000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8000 2000 v4e3t4_8000 v4e3s_5

theorem v4e3s_3 : ((Fpairs6s3.drop 6000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 6000 2000 v4e3t3_6000 v4e3s_4

theorem v4e3s_2 : ((Fpairs6s3.drop 4000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4000 2000 v4e3t2_4000 v4e3s_3

theorem v4e3s_1 : ((Fpairs6s3.drop 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2000 2000 v4e3t1_2000 v4e3s_2

theorem v4e3s_0 : ((Fpairs6s3.drop 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 0 2000 v4e3t0_0 v4e3s_1

theorem F6s3_err_true : F6s3_err = true := v4e3s_0

end B5Q
