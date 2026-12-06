import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem scanOuter8s2_0 : forall i : Nat, 0 <= i -> i < 40 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact B5QS2Scan8s2Chunk0.scanInner8s2_per_0

theorem scanOuter8s2_1 : forall i : Nat, 40 <= i -> i < 80 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact B5QS2Scan8s2Chunk1.scanInner8s2_per_40

theorem scanOuter8s2_2 : forall i : Nat, 80 <= i -> i < 120 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact B5QS2Scan8s2Chunk2.scanInner8s2_per_80

theorem scanOuter8s2_3 : forall i : Nat, 120 <= i -> i < 154 -> (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by
  intro i hlo hhi
  exact B5QS2Scan8s2Chunk3.scanInner8s2_per_120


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
  simp [B5QS2Scan8s2Chunk0.scanInner8s2_per_0, B5QS2Scan8s2Chunk0.scanInner8s2_per_1, B5QS2Scan8s2Chunk0.scanInner8s2_per_2, B5QS2Scan8s2Chunk0.scanInner8s2_per_3, B5QS2Scan8s2Chunk0.scanInner8s2_per_4, B5QS2Scan8s2Chunk0.scanInner8s2_per_5, B5QS2Scan8s2Chunk0.scanInner8s2_per_6, B5QS2Scan8s2Chunk0.scanInner8s2_per_7, B5QS2Scan8s2Chunk0.scanInner8s2_per_8, B5QS2Scan8s2Chunk0.scanInner8s2_per_9, B5QS2Scan8s2Chunk0.scanInner8s2_per_10, B5QS2Scan8s2Chunk0.scanInner8s2_per_11, B5QS2Scan8s2Chunk0.scanInner8s2_per_12, B5QS2Scan8s2Chunk0.scanInner8s2_per_13, B5QS2Scan8s2Chunk0.scanInner8s2_per_14, B5QS2Scan8s2Chunk0.scanInner8s2_per_15, B5QS2Scan8s2Chunk0.scanInner8s2_per_16, B5QS2Scan8s2Chunk0.scanInner8s2_per_17, B5QS2Scan8s2Chunk0.scanInner8s2_per_18, B5QS2Scan8s2Chunk0.scanInner8s2_per_19, B5QS2Scan8s2Chunk0.scanInner8s2_per_20, B5QS2Scan8s2Chunk0.scanInner8s2_per_21, B5QS2Scan8s2Chunk0.scanInner8s2_per_22, B5QS2Scan8s2Chunk0.scanInner8s2_per_23, B5QS2Scan8s2Chunk0.scanInner8s2_per_24, B5QS2Scan8s2Chunk0.scanInner8s2_per_25, B5QS2Scan8s2Chunk0.scanInner8s2_per_26, B5QS2Scan8s2Chunk0.scanInner8s2_per_27, B5QS2Scan8s2Chunk0.scanInner8s2_per_28, B5QS2Scan8s2Chunk0.scanInner8s2_per_29, B5QS2Scan8s2Chunk0.scanInner8s2_per_30, B5QS2Scan8s2Chunk0.scanInner8s2_per_31, B5QS2Scan8s2Chunk0.scanInner8s2_per_32, B5QS2Scan8s2Chunk0.scanInner8s2_per_33, B5QS2Scan8s2Chunk0.scanInner8s2_per_34, B5QS2Scan8s2Chunk0.scanInner8s2_per_35, B5QS2Scan8s2Chunk0.scanInner8s2_per_36, B5QS2Scan8s2Chunk0.scanInner8s2_per_37, B5QS2Scan8s2Chunk0.scanInner8s2_per_38, B5QS2Scan8s2Chunk1.scanInner8s2_per_39, B5QS2Scan8s2Chunk1.scanInner8s2_per_40, B5QS2Scan8s2Chunk1.scanInner8s2_per_41, B5QS2Scan8s2Chunk1.scanInner8s2_per_42, B5QS2Scan8s2Chunk1.scanInner8s2_per_43, B5QS2Scan8s2Chunk1.scanInner8s2_per_44, B5QS2Scan8s2Chunk1.scanInner8s2_per_45, B5QS2Scan8s2Chunk1.scanInner8s2_per_46, B5QS2Scan8s2Chunk1.scanInner8s2_per_47, B5QS2Scan8s2Chunk1.scanInner8s2_per_48, B5QS2Scan8s2Chunk1.scanInner8s2_per_49, B5QS2Scan8s2Chunk1.scanInner8s2_per_50, B5QS2Scan8s2Chunk1.scanInner8s2_per_51, B5QS2Scan8s2Chunk1.scanInner8s2_per_52, B5QS2Scan8s2Chunk1.scanInner8s2_per_53, B5QS2Scan8s2Chunk1.scanInner8s2_per_54, B5QS2Scan8s2Chunk1.scanInner8s2_per_55, B5QS2Scan8s2Chunk1.scanInner8s2_per_56, B5QS2Scan8s2Chunk1.scanInner8s2_per_57, B5QS2Scan8s2Chunk1.scanInner8s2_per_58, B5QS2Scan8s2Chunk1.scanInner8s2_per_59, B5QS2Scan8s2Chunk1.scanInner8s2_per_60, B5QS2Scan8s2Chunk1.scanInner8s2_per_61, B5QS2Scan8s2Chunk1.scanInner8s2_per_62, B5QS2Scan8s2Chunk1.scanInner8s2_per_63, B5QS2Scan8s2Chunk1.scanInner8s2_per_64, B5QS2Scan8s2Chunk1.scanInner8s2_per_65, B5QS2Scan8s2Chunk1.scanInner8s2_per_66, B5QS2Scan8s2Chunk1.scanInner8s2_per_67, B5QS2Scan8s2Chunk1.scanInner8s2_per_68, B5QS2Scan8s2Chunk1.scanInner8s2_per_69, B5QS2Scan8s2Chunk1.scanInner8s2_per_70, B5QS2Scan8s2Chunk1.scanInner8s2_per_71, B5QS2Scan8s2Chunk1.scanInner8s2_per_72, B5QS2Scan8s2Chunk1.scanInner8s2_per_73, B5QS2Scan8s2Chunk1.scanInner8s2_per_74, B5QS2Scan8s2Chunk1.scanInner8s2_per_75, B5QS2Scan8s2Chunk1.scanInner8s2_per_76, B5QS2Scan8s2Chunk1.scanInner8s2_per_77, B5QS2Scan8s2Chunk2.scanInner8s2_per_78, B5QS2Scan8s2Chunk2.scanInner8s2_per_79, B5QS2Scan8s2Chunk2.scanInner8s2_per_80, B5QS2Scan8s2Chunk2.scanInner8s2_per_81, B5QS2Scan8s2Chunk2.scanInner8s2_per_82, B5QS2Scan8s2Chunk2.scanInner8s2_per_83, B5QS2Scan8s2Chunk2.scanInner8s2_per_84, B5QS2Scan8s2Chunk2.scanInner8s2_per_85, B5QS2Scan8s2Chunk2.scanInner8s2_per_86, B5QS2Scan8s2Chunk2.scanInner8s2_per_87, B5QS2Scan8s2Chunk2.scanInner8s2_per_88, B5QS2Scan8s2Chunk2.scanInner8s2_per_89, B5QS2Scan8s2Chunk2.scanInner8s2_per_90, B5QS2Scan8s2Chunk2.scanInner8s2_per_91, B5QS2Scan8s2Chunk2.scanInner8s2_per_92, B5QS2Scan8s2Chunk2.scanInner8s2_per_93, B5QS2Scan8s2Chunk2.scanInner8s2_per_94, B5QS2Scan8s2Chunk2.scanInner8s2_per_95, B5QS2Scan8s2Chunk2.scanInner8s2_per_96, B5QS2Scan8s2Chunk2.scanInner8s2_per_97, B5QS2Scan8s2Chunk2.scanInner8s2_per_98, B5QS2Scan8s2Chunk2.scanInner8s2_per_99, B5QS2Scan8s2Chunk2.scanInner8s2_per_100, B5QS2Scan8s2Chunk2.scanInner8s2_per_101, B5QS2Scan8s2Chunk2.scanInner8s2_per_102, B5QS2Scan8s2Chunk2.scanInner8s2_per_103, B5QS2Scan8s2Chunk2.scanInner8s2_per_104, B5QS2Scan8s2Chunk2.scanInner8s2_per_105, B5QS2Scan8s2Chunk2.scanInner8s2_per_106, B5QS2Scan8s2Chunk2.scanInner8s2_per_107, B5QS2Scan8s2Chunk2.scanInner8s2_per_108, B5QS2Scan8s2Chunk2.scanInner8s2_per_109, B5QS2Scan8s2Chunk2.scanInner8s2_per_110, B5QS2Scan8s2Chunk2.scanInner8s2_per_111, B5QS2Scan8s2Chunk2.scanInner8s2_per_112, B5QS2Scan8s2Chunk2.scanInner8s2_per_113, B5QS2Scan8s2Chunk2.scanInner8s2_per_114, B5QS2Scan8s2Chunk2.scanInner8s2_per_115, B5QS2Scan8s2Chunk2.scanInner8s2_per_116, B5QS2Scan8s2Chunk3.scanInner8s2_per_117, B5QS2Scan8s2Chunk3.scanInner8s2_per_118, B5QS2Scan8s2Chunk3.scanInner8s2_per_119, B5QS2Scan8s2Chunk3.scanInner8s2_per_120, B5QS2Scan8s2Chunk3.scanInner8s2_per_121, B5QS2Scan8s2Chunk3.scanInner8s2_per_122, B5QS2Scan8s2Chunk3.scanInner8s2_per_123, B5QS2Scan8s2Chunk3.scanInner8s2_per_124, B5QS2Scan8s2Chunk3.scanInner8s2_per_125, B5QS2Scan8s2Chunk3.scanInner8s2_per_126, B5QS2Scan8s2Chunk3.scanInner8s2_per_127, B5QS2Scan8s2Chunk3.scanInner8s2_per_128, B5QS2Scan8s2Chunk3.scanInner8s2_per_129, B5QS2Scan8s2Chunk3.scanInner8s2_per_130, B5QS2Scan8s2Chunk3.scanInner8s2_per_131, B5QS2Scan8s2Chunk3.scanInner8s2_per_132, B5QS2Scan8s2Chunk3.scanInner8s2_per_133, B5QS2Scan8s2Chunk3.scanInner8s2_per_134, B5QS2Scan8s2Chunk3.scanInner8s2_per_135, B5QS2Scan8s2Chunk3.scanInner8s2_per_136, B5QS2Scan8s2Chunk3.scanInner8s2_per_137, B5QS2Scan8s2Chunk3.scanInner8s2_per_138, B5QS2Scan8s2Chunk3.scanInner8s2_per_139, B5QS2Scan8s2Chunk3.scanInner8s2_per_140, B5QS2Scan8s2Chunk3.scanInner8s2_per_141, B5QS2Scan8s2Chunk3.scanInner8s2_per_142, B5QS2Scan8s2Chunk3.scanInner8s2_per_143, B5QS2Scan8s2Chunk3.scanInner8s2_per_144, B5QS2Scan8s2Chunk3.scanInner8s2_per_145, B5QS2Scan8s2Chunk3.scanInner8s2_per_146, B5QS2Scan8s2Chunk3.scanInner8s2_per_147, B5QS2Scan8s2Chunk3.scanInner8s2_per_148, B5QS2Scan8s2Chunk3.scanInner8s2_per_149, B5QS2Scan8s2Chunk3.scanInner8s2_per_150, B5QS2Scan8s2Chunk3.scanInner8s2_per_151, B5QS2Scan8s2Chunk3.scanInner8s2_per_152, B5QS2Scan8s2Chunk3.scanInner8s2_per_153]
