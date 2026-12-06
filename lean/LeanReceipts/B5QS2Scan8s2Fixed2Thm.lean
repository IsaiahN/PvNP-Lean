import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed
import LeanReceipts.B5QS2Scan8s2Fixed2
import LeanReceipts.B5QS2Scan8s2Fixed2Chunk3
import LeanReceipts.B5QS2Scan8s2Fixed2Chunk2
import LeanReceipts.B5QS2Scan8s2Fixed2Chunk1
import LeanReceipts.B5QS2Scan8s2Fixed2Chunk0

/- B5QS2Scan8s2Fixed2Thm: the corrected 8s2 scan's THEOREM and the
relation to the landed reading. The landed scan (B5QS2Scan8s2Fixed's
grpScan8s2_fixed) reads its p-fire at slot 8 - inside its own
compatibility range - so its predicate is a tautology (the probe
B5QProbe82Tauto's class; here re-banked) and its TRUE verdict is
vacuous. The corrected scan (grpScan8s2_fixed2, the p-fire at slot 15,
disjoint from the compatibility's slots 0..14) is NOT a tautology and
its verdict is informative. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The generic bounded-index extraction (the Outer's proven pattern). -/
theorem existsGetD82f2 {α : Type} {x : α} : ∀ (l : List α), x ∈ l → ∀ (d : α),
    ∃ i, i < l.length ∧ l.getD i d = x := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a as ih =>
    intro hx d
    rcases List.mem_cons.mp hx with hxe | hx'
    · subst hxe
      exact ⟨0, by simp, List.getD_cons_zero⟩
    · obtain ⟨i, hi, hget⟩ := ih hx' d
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [List.length_cons] at hi ⊢
        omega
      · rw [List.getD_cons_succ]
        exact hget

/-- The heads' bounded-index decomposition. -/
theorem headGroups8s2f2_mem_getD (hs : List Bool) (hm : hs ∈ headGroups8s2) :
    ∃ i, i < headGroups8s2.length ∧ headGroups8s2.getD i [] = hs :=
  existsGetD82f2 headGroups8s2 hm []

/-- The drop-8/getD-8 bridge (the landed pFire's first slot is slot 8). -/
theorem getD_drop8 (l : List Bool) : (l.drop 8).getD 0 false = l.getD 8 false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- THE TAUTOLOGY (re-banked): the landed scan's predicate is true for
every pair whatsoever - slot 8 is among compatS8's checked slots (the 15
cert points are pairwise distinct, idxOf pt8_8 = 8) against the label
certLab8s2[8] = true, and the landed pFireS8 reads exactly that slot. -/
theorem scanPred8s2_tauto (hs rs : List Bool) : scanPred8s2 hs rs = true := by
  unfold scanPred8s2 pFireS8
  cases hb1 : (hs.drop 8).getD 0 false with
  | true => simp
  | false =>
    cases hb2 : (rs.drop 8).getD 0 false with
    | true => simp
    | false =>
      have h1 : hs.getD 8 false = false := by rw [← getD_drop8]; exact hb1
      have h2 : rs.getD 8 false = false := by rw [← getD_drop8]; exact hb2
      have hidx : cert8s2.idxOf pt8_8 = 8 := by decide
      have hmem : pt8_8 ∈ cert8s2 := by decide
      have hlab : atB certLab8s2 8 = true := by decide
      have hall : (cert8s2.all (fun a =>
          let k := cert8s2.idxOf a
          ((hs.getD k false || rs.getD k false) == atB certLab8s2 k))) = false := by
        cases hc : (cert8s2.all (fun a =>
            let k := cert8s2.idxOf a
            ((hs.getD k false || rs.getD k false) == atB certLab8s2 k))) with
        | true =>
          rw [List.all_eq_true] at hc
          have hcon := hc pt8_8 hmem
          have hcon2 : ((hs.getD 8 false || rs.getD 8 false) == atB certLab8s2 8) = true := hcon
          rw [h1, h2, hlab, Bool.or_self] at hcon2
          exact absurd hcon2 (by decide)
        | false => rfl
      unfold compatS8
      rw [hall]
      simp

/-- The landed scan's TRUE verdict is VACUOUS: it follows from the
tautology alone, with no data. -/
theorem grpScan8s2_fixed_vacuous : grpScan8s2_fixed = true := by
  unfold grpScan8s2_fixed
  apply List.all_eq_true.mpr
  intro hs _
  apply List.all_eq_true.mpr
  intro rs _
  exact scanPred8s2_tauto hs rs

/-- The corrected scan's truth: every head group's rest-scan holds - the
outer threading over the per-head decides (the Fixed2 chunk files'
theorems), dispatched by the member's bounded index. -/
theorem scanAll8s2f2 : (headGroups8s2.all (fun hs =>
    (restGroups8s2.all (scanPred8s2f2 hs)))) = true := by
  apply List.all_eq_true.mpr
  intro hs hm
  obtain ⟨i, hi, hget⟩ := headGroups8s2f2_mem_getD hs hm
  rw [← hget]
  have h154 : headGroups8s2.length = 154 := by decide
  rw [h154] at hi
  interval_cases i
  all_goals simp only [scanInner8s2f2_per_0, scanInner8s2f2_per_1, scanInner8s2f2_per_2, scanInner8s2f2_per_3, scanInner8s2f2_per_4, scanInner8s2f2_per_5, scanInner8s2f2_per_6, scanInner8s2f2_per_7, scanInner8s2f2_per_8, scanInner8s2f2_per_9, scanInner8s2f2_per_10, scanInner8s2f2_per_11, scanInner8s2f2_per_12, scanInner8s2f2_per_13, scanInner8s2f2_per_14, scanInner8s2f2_per_15, scanInner8s2f2_per_16, scanInner8s2f2_per_17, scanInner8s2f2_per_18, scanInner8s2f2_per_19, scanInner8s2f2_per_20, scanInner8s2f2_per_21, scanInner8s2f2_per_22, scanInner8s2f2_per_23, scanInner8s2f2_per_24, scanInner8s2f2_per_25, scanInner8s2f2_per_26, scanInner8s2f2_per_27, scanInner8s2f2_per_28, scanInner8s2f2_per_29, scanInner8s2f2_per_30, scanInner8s2f2_per_31, scanInner8s2f2_per_32, scanInner8s2f2_per_33, scanInner8s2f2_per_34, scanInner8s2f2_per_35, scanInner8s2f2_per_36, scanInner8s2f2_per_37, scanInner8s2f2_per_38, scanInner8s2f2_per_39, scanInner8s2f2_per_40, scanInner8s2f2_per_41, scanInner8s2f2_per_42, scanInner8s2f2_per_43, scanInner8s2f2_per_44, scanInner8s2f2_per_45, scanInner8s2f2_per_46, scanInner8s2f2_per_47, scanInner8s2f2_per_48, scanInner8s2f2_per_49, scanInner8s2f2_per_50, scanInner8s2f2_per_51, scanInner8s2f2_per_52, scanInner8s2f2_per_53, scanInner8s2f2_per_54, scanInner8s2f2_per_55, scanInner8s2f2_per_56, scanInner8s2f2_per_57, scanInner8s2f2_per_58, scanInner8s2f2_per_59, scanInner8s2f2_per_60, scanInner8s2f2_per_61, scanInner8s2f2_per_62, scanInner8s2f2_per_63, scanInner8s2f2_per_64, scanInner8s2f2_per_65, scanInner8s2f2_per_66, scanInner8s2f2_per_67, scanInner8s2f2_per_68, scanInner8s2f2_per_69, scanInner8s2f2_per_70, scanInner8s2f2_per_71, scanInner8s2f2_per_72, scanInner8s2f2_per_73, scanInner8s2f2_per_74, scanInner8s2f2_per_75, scanInner8s2f2_per_76, scanInner8s2f2_per_77, scanInner8s2f2_per_78, scanInner8s2f2_per_79, scanInner8s2f2_per_80, scanInner8s2f2_per_81, scanInner8s2f2_per_82, scanInner8s2f2_per_83, scanInner8s2f2_per_84, scanInner8s2f2_per_85, scanInner8s2f2_per_86, scanInner8s2f2_per_87, scanInner8s2f2_per_88, scanInner8s2f2_per_89, scanInner8s2f2_per_90, scanInner8s2f2_per_91, scanInner8s2f2_per_92, scanInner8s2f2_per_93, scanInner8s2f2_per_94, scanInner8s2f2_per_95, scanInner8s2f2_per_96, scanInner8s2f2_per_97, scanInner8s2f2_per_98, scanInner8s2f2_per_99, scanInner8s2f2_per_100, scanInner8s2f2_per_101, scanInner8s2f2_per_102, scanInner8s2f2_per_103, scanInner8s2f2_per_104, scanInner8s2f2_per_105, scanInner8s2f2_per_106, scanInner8s2f2_per_107, scanInner8s2f2_per_108, scanInner8s2f2_per_109, scanInner8s2f2_per_110, scanInner8s2f2_per_111, scanInner8s2f2_per_112, scanInner8s2f2_per_113, scanInner8s2f2_per_114, scanInner8s2f2_per_115, scanInner8s2f2_per_116, scanInner8s2f2_per_117, scanInner8s2f2_per_118, scanInner8s2f2_per_119, scanInner8s2f2_per_120, scanInner8s2f2_per_121, scanInner8s2f2_per_122, scanInner8s2f2_per_123, scanInner8s2f2_per_124, scanInner8s2f2_per_125, scanInner8s2f2_per_126, scanInner8s2f2_per_127, scanInner8s2f2_per_128, scanInner8s2f2_per_129, scanInner8s2f2_per_130, scanInner8s2f2_per_131, scanInner8s2f2_per_132, scanInner8s2f2_per_133, scanInner8s2f2_per_134, scanInner8s2f2_per_135, scanInner8s2f2_per_136, scanInner8s2f2_per_137, scanInner8s2f2_per_138, scanInner8s2f2_per_139, scanInner8s2f2_per_140, scanInner8s2f2_per_141, scanInner8s2f2_per_142, scanInner8s2f2_per_143, scanInner8s2f2_per_144, scanInner8s2f2_per_145, scanInner8s2f2_per_146, scanInner8s2f2_per_147, scanInner8s2f2_per_148, scanInner8s2f2_per_149, scanInner8s2f2_per_150, scanInner8s2f2_per_151, scanInner8s2f2_per_152, scanInner8s2f2_per_153]

/-- The corrected scan's truth (the kernel's verdict, via the chunked
dispatch). -/
theorem grpScan8s2_fixed2_true : grpScan8s2_fixed2 = true := by
  unfold grpScan8s2_fixed2
  exact scanAll8s2f2

/-- The corrected predicate is NOT a tautology: it rejects the pair
(hs = the cert labels padded with a false p-slot, rs = the all-false
row) - so the corrected scan's TRUE verdict is informative. -/
theorem scanPred8s2f2_nonvacuous :
    scanPred8s2f2 ((List.range 15).map (fun k => atB certLab8s2 k) ++ [false])
      (List.replicate 16 false) = false := by
  decide

#check @grpScan8s2_fixed2_true
#check @grpScan8s2_fixed_vacuous
#check @scanPred8s2f2_nonvacuous
#print axioms grpScan8s2_fixed2_true
#print axioms grpScan8s2_fixed_vacuous
#print axioms scanPred8s2f2_nonvacuous

end B5Q
