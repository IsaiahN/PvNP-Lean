import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QTakeSplit

import LeanReceipts.B5QFixF6s3ErrBL0
import LeanReceipts.B5QFixF6s3ErrBL0
import LeanReceipts.B5QFixF6s3ErrBL1
import LeanReceipts.B5QFixF6s3ErrBL1
import LeanReceipts.B5QFixF6s3ErrBL2
import LeanReceipts.B5QFixF6s3ErrBL2
import LeanReceipts.B5QFixF6s3ErrBL3
import LeanReceipts.B5QFixF6s3ErrBL3
import LeanReceipts.B5QFixF6s3ErrBL4
import LeanReceipts.B5QFixF6s3ErrBL4
import LeanReceipts.B5QFixF6s3ErrBL5
import LeanReceipts.B5QFixF6s3ErrBL5
import LeanReceipts.B5QFixF6s3ErrBL6
import LeanReceipts.B5QFixF6s3ErrBL6
import LeanReceipts.B5QFixF6s3ErrBL7
import LeanReceipts.B5QFixF6s3ErrBL7
import LeanReceipts.B5QFixF6s3ErrBL8
import LeanReceipts.B5QFixF6s3ErrBL8
import LeanReceipts.B5QFixF6s3ErrBL9
import LeanReceipts.B5QFixF6s3ErrBL9
import LeanReceipts.B5QFixF6s3ErrBL10
import LeanReceipts.B5QFixF6s3ErrBL10
import LeanReceipts.B5QFixF6s3ErrBL11
import LeanReceipts.B5QFixF6s3ErrBL11
import LeanReceipts.B5QFixF6s3ErrBL12
import LeanReceipts.B5QFixF6s3ErrBL12
import LeanReceipts.B5QFixF6s3ErrBL13
import LeanReceipts.B5QFixF6s3ErrBL13
import LeanReceipts.B5QFixF6s3ErrBL14
import LeanReceipts.B5QFixF6s3ErrBL14
import LeanReceipts.B5QFixF6s3ErrBL15
import LeanReceipts.B5QFixF6s3ErrBL15
import LeanReceipts.B5QFixF6s3ErrBL16
import LeanReceipts.B5QFixF6s3ErrBL16
import LeanReceipts.B5QFixF6s3ErrBL17
import LeanReceipts.B5QFixF6s3ErrBL17
import LeanReceipts.B5QFixF6s3ErrBL18
import LeanReceipts.B5QFixF6s3ErrBL18
import LeanReceipts.B5QFixF6s3ErrBL19
import LeanReceipts.B5QFixF6s3ErrBL19
import LeanReceipts.B5QFixF6s3ErrBL20
import LeanReceipts.B5QFixF6s3ErrBL20
import LeanReceipts.B5QFixF6s3ErrBL21
import LeanReceipts.B5QFixF6s3ErrBL21
import LeanReceipts.B5QFixF6s3ErrBL22
import LeanReceipts.B5QFixF6s3ErrBL22
import LeanReceipts.B5QFixF6s3ErrBL23
import LeanReceipts.B5QFixF6s3ErrBL23

-- B5QFixF6s3ErrLF: the flat composition (the literal-count segment products).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3lfvac : ((Fpairs6s3.drop 46792).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := rfl

theorem v4e3lf_23 : ((Fpairs6s3.drop 46000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46000 792 v4e3bl23_46000 v4e3lfvac

theorem v4e3lf_22 : ((Fpairs6s3.drop 44000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44000 2000 v4e3bl22_44000 v4e3lf_23

theorem v4e3lf_21 : ((Fpairs6s3.drop 42000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42000 2000 v4e3bl21_42000 v4e3lf_22

theorem v4e3lf_20 : ((Fpairs6s3.drop 40000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40000 2000 v4e3bl20_40000 v4e3lf_21

theorem v4e3lf_19 : ((Fpairs6s3.drop 38000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38000 2000 v4e3bl19_38000 v4e3lf_20

theorem v4e3lf_18 : ((Fpairs6s3.drop 36000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 36000 2000 v4e3bl18_36000 v4e3lf_19

theorem v4e3lf_17 : ((Fpairs6s3.drop 34000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34000 2000 v4e3bl17_34000 v4e3lf_18

theorem v4e3lf_16 : ((Fpairs6s3.drop 32000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 32000 2000 v4e3bl16_32000 v4e3lf_17

theorem v4e3lf_15 : ((Fpairs6s3.drop 30000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 30000 2000 v4e3bl15_30000 v4e3lf_16

theorem v4e3lf_14 : ((Fpairs6s3.drop 28000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28000 2000 v4e3bl14_28000 v4e3lf_15

theorem v4e3lf_13 : ((Fpairs6s3.drop 26000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26000 2000 v4e3bl13_26000 v4e3lf_14

theorem v4e3lf_12 : ((Fpairs6s3.drop 24000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24000 2000 v4e3bl12_24000 v4e3lf_13

theorem v4e3lf_11 : ((Fpairs6s3.drop 22000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22000 2000 v4e3bl11_22000 v4e3lf_12

theorem v4e3lf_10 : ((Fpairs6s3.drop 20000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20000 2000 v4e3bl10_20000 v4e3lf_11

theorem v4e3lf_9 : ((Fpairs6s3.drop 18000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18000 2000 v4e3bl9_18000 v4e3lf_10

theorem v4e3lf_8 : ((Fpairs6s3.drop 16000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16000 2000 v4e3bl8_16000 v4e3lf_9

theorem v4e3lf_7 : ((Fpairs6s3.drop 14000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 14000 2000 v4e3bl7_14000 v4e3lf_8

theorem v4e3lf_6 : ((Fpairs6s3.drop 12000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 12000 2000 v4e3bl6_12000 v4e3lf_7

theorem v4e3lf_5 : ((Fpairs6s3.drop 10000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10000 2000 v4e3bl5_10000 v4e3lf_6

theorem v4e3lf_4 : ((Fpairs6s3.drop 8000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8000 2000 v4e3bl4_8000 v4e3lf_5

theorem v4e3lf_3 : ((Fpairs6s3.drop 6000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 6000 2000 v4e3bl3_6000 v4e3lf_4

theorem v4e3lf_2 : ((Fpairs6s3.drop 4000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4000 2000 v4e3bl2_4000 v4e3lf_3

theorem v4e3lf_1 : ((Fpairs6s3.drop 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2000 2000 v4e3bl1_2000 v4e3lf_2

theorem v4e3lf_0 : ((Fpairs6s3.drop 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 0 2000 v4e3bl0_0 v4e3lf_1

theorem F6s3_err_true : F6s3_err = true := v4e3lf_0

end B5Q
