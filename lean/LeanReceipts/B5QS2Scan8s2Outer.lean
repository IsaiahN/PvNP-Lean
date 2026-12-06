import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed
import LeanReceipts.B5QS2Scan8s2Chunk3
import LeanReceipts.B5QS2Scan8s2Chunk2
import LeanReceipts.B5QS2Scan8s2Chunk1
import LeanReceipts.B5QS2Scan8s2Chunk0

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem scanOuter8s2_0 : forall i : Nat, 0 <= i -> i < 40 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact scanInner8s2_per_0

theorem scanOuter8s2_1 : forall i : Nat, 40 <= i -> i < 80 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact scanInner8s2_per_40

theorem scanOuter8s2_2 : forall i : Nat, 80 <= i -> i < 120 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact scanInner8s2_per_80

theorem scanOuter8s2_3 : forall i : Nat, 120 <= i -> i < 154 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact scanInner8s2_per_120


/-- The member's index decomposition: the headGroups8s2's member at the
index i is the getD at i (the list's own indexing). -/
theorem headGroups8s2_mem_getD (hs : List Bool) (hm : hs ∈ headGroups8s2) :
    ∃ i, i < headGroups8s2.length ∧ headGroups8s2.getD i [] = hs := by
  have hlen : headGroups8s2.length = 154 := by decide
  have hall : (headGroups8s2.all (fun x => x ∈ headGroups8s2)) = true := by decide
  have hmem : (headGroups8s2.all (fun x => decide (x ∈ headGroups8s2))) = true := by
    rw [hall]
  apply List.all_eq_true.mp hmem hs hm
  intro i hi hget
  exact ⟨i, hi, hget.symm⟩

/-- The 8s2 window's scan: every head group's rest-scan holds - the outer
threading over the per-head decides (the chunk files' theorems). -/
theorem scanAll8s2 : (headGroups8s2.all (fun hs =>
    (restGroups8s2.all (scanPred8s2 hs)))) = true := by
  apply List.all_eq_true.mpr
  intro hs hm
  obtain ⟨i, hi, hget⟩ := headGroups8s2_mem_getD hs hm
  rw [hget]
  -- the range dispatch over the 4 chunk files
  have h154 : headGroups8s2.length = 154 := by decide
  simp [scanInner8s2_per_0, scanInner8s2_per_1, scanInner8s2_per_2, scanInner8s2_per_3, scanInner8s2_per_4, scanInner8s2_per_5, scanInner8s2_per_6, scanInner8s2_per_7, scanInner8s2_per_8, scanInner8s2_per_9, scanInner8s2_per_10, scanInner8s2_per_11, scanInner8s2_per_12, scanInner8s2_per_13, scanInner8s2_per_14, scanInner8s2_per_15, scanInner8s2_per_16, scanInner8s2_per_17, scanInner8s2_per_18, scanInner8s2_per_19, scanInner8s2_per_20, scanInner8s2_per_21, scanInner8s2_per_22, scanInner8s2_per_23, scanInner8s2_per_24, scanInner8s2_per_25, scanInner8s2_per_26, scanInner8s2_per_27, scanInner8s2_per_28, scanInner8s2_per_29, scanInner8s2_per_30, scanInner8s2_per_31, scanInner8s2_per_32, scanInner8s2_per_33, scanInner8s2_per_34, scanInner8s2_per_35, scanInner8s2_per_36, scanInner8s2_per_37, scanInner8s2_per_38, scanInner8s2_per_39, scanInner8s2_per_40, scanInner8s2_per_41, scanInner8s2_per_42, scanInner8s2_per_43, scanInner8s2_per_44, scanInner8s2_per_45, scanInner8s2_per_46, scanInner8s2_per_47, scanInner8s2_per_48, scanInner8s2_per_49, scanInner8s2_per_50, scanInner8s2_per_51, scanInner8s2_per_52, scanInner8s2_per_53, scanInner8s2_per_54, scanInner8s2_per_55, scanInner8s2_per_56, scanInner8s2_per_57, scanInner8s2_per_58, scanInner8s2_per_59, scanInner8s2_per_60, scanInner8s2_per_61, scanInner8s2_per_62, scanInner8s2_per_63, scanInner8s2_per_64, scanInner8s2_per_65, scanInner8s2_per_66, scanInner8s2_per_67, scanInner8s2_per_68, scanInner8s2_per_69, scanInner8s2_per_70, scanInner8s2_per_71, scanInner8s2_per_72, scanInner8s2_per_73, scanInner8s2_per_74, scanInner8s2_per_75, scanInner8s2_per_76, scanInner8s2_per_77, scanInner8s2_per_78, scanInner8s2_per_79, scanInner8s2_per_80, scanInner8s2_per_81, scanInner8s2_per_82, scanInner8s2_per_83, scanInner8s2_per_84, scanInner8s2_per_85, scanInner8s2_per_86, scanInner8s2_per_87, scanInner8s2_per_88, scanInner8s2_per_89, scanInner8s2_per_90, scanInner8s2_per_91, scanInner8s2_per_92, scanInner8s2_per_93, scanInner8s2_per_94, scanInner8s2_per_95, scanInner8s2_per_96, scanInner8s2_per_97, scanInner8s2_per_98, scanInner8s2_per_99, scanInner8s2_per_100, scanInner8s2_per_101, scanInner8s2_per_102, scanInner8s2_per_103, scanInner8s2_per_104, scanInner8s2_per_105, scanInner8s2_per_106, scanInner8s2_per_107, scanInner8s2_per_108, scanInner8s2_per_109, scanInner8s2_per_110, scanInner8s2_per_111, scanInner8s2_per_112, scanInner8s2_per_113, scanInner8s2_per_114, scanInner8s2_per_115, scanInner8s2_per_116, scanInner8s2_per_117, scanInner8s2_per_118, scanInner8s2_per_119, scanInner8s2_per_120, scanInner8s2_per_121, scanInner8s2_per_122, scanInner8s2_per_123, scanInner8s2_per_124, scanInner8s2_per_125, scanInner8s2_per_126, scanInner8s2_per_127, scanInner8s2_per_128, scanInner8s2_per_129, scanInner8s2_per_130, scanInner8s2_per_131, scanInner8s2_per_132, scanInner8s2_per_133, scanInner8s2_per_134, scanInner8s2_per_135, scanInner8s2_per_136, scanInner8s2_per_137, scanInner8s2_per_138, scanInner8s2_per_139, scanInner8s2_per_140, scanInner8s2_per_141, scanInner8s2_per_142, scanInner8s2_per_143, scanInner8s2_per_144, scanInner8s2_per_145, scanInner8s2_per_146, scanInner8s2_per_147, scanInner8s2_per_148, scanInner8s2_per_149, scanInner8s2_per_150, scanInner8s2_per_151, scanInner8s2_per_152, scanInner8s2_per_153]
