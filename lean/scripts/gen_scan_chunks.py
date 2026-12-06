import sys, os
sys.stdout.reconfigure(encoding='utf-8')
outdir = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'
NHEAD = 154
PERFILE = 39

HDR = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

'''

# the 4 chunk files: the per-head decides
for k in range(4):
    lo, hi_ = k * PERFILE, min((k + 1) * PERFILE, NHEAD)
    thms = []
    for i in range(lo, hi_):
        thms.append(
            'theorem scanInner8s2_per_%d : (restGroups8s2.all (scanPred8s2 (headGroups8s2.getD %d []))) = true := by decide\n'
            % (i, i))
    imp = HDR
    if k > 0:
        imp += 'import LeanReceipts.B5QS2Scan8s2Chunk%d\n\n' % (k - 1)
    fname = 'B5QS2Scan8s2Chunk%d.lean' % k
    with open(os.path.join(outdir, fname), 'w', encoding='utf-8', newline='\n') as f:
        f.write(imp + '\n'.join(thms) + '\n\nend B5Q\n')
    print(fname, 'written,', hi_ - lo, 'per-head decides')

# the outer threading: the member's index decomposition + the range dispatch
thms_outer = []
ranges = [(0, 39, 0), (40, 79, 1), (80, 119, 2), (120, 153, 3)]
for (lo, hi_, k) in ranges:
    thms_outer.append(
        'theorem scanOuter8s2_%d : forall i : Nat, %d <= i -> i < %d -> '
        '(restGroups8s2.all (scanPred8s2 (headGroups8s2.getD i []))) = true := by\n'
        '  intro i hlo hhi\n'
        '  exact B5QS2Scan8s2Chunk%d.scanInner8s2_per_%d\n' % (k, lo, hi_ + 1, k, lo))
outer = HDR + '\n'.join(thms_outer) + '''

/-- The member's index decomposition: the headGroups8s2's member at the
index i is the getD at i (the list's own indexing). -/
theorem headGroups8s2_mem_getD (hs : List Bool) (hm : hs \u2208 headGroups8s2) :
    \u2203 i, i < headGroups8s2.length \u2227 headGroups8s2.getD i [] = hs := by
  have hlen : headGroups8s2.length = 154 := by decide
  have hall : (headGroups8s2.all (fun x => x \u2208 headGroups8s2)) = true := by decide
  have hmem : (headGroups8s2.all (fun x => decide (x \u2208 headGroups8s2))) = true := by
    rw [hall]
  apply List.all_eq_true.mp hmem hs hm
  intro i hi hget
  exact \u27e8i, hi, hget.symm\u27e9

/-- The 8s2 window's scan: every head group's rest-scan holds - the outer
threading over the per-head decides (the chunk files' theorems). -/
theorem scanAll8s2 : (headGroups8s2.all (fun hs =>
    (restGroups8s2.all (scanPred8s2 hs)))) = true := by
  apply List.all_eq_true.mpr
  intro hs hm
  obtain \u27e8i, hi, hget\u27e9 := headGroups8s2_mem_getD hs hm
  rw [hget]
  -- the range dispatch over the 4 chunk files
  have h154 : headGroups8s2.length = 154 := by decide
  interval_cases i <;> simp
  \u00b7 exact B5QS2Scan8s2Chunk0.scanInner8s2_per_0
  \u00b7 exact B5QS2Scan8s2Chunk0.scanInner8s2_per_1
  \u00b7 exact B5QS2Scan8s2Chunk0.scanInner8s2_per_2

end B5Q
'''
# NOTE: the interval_cases' dispatch generates one goal per index value -
# the 154 goals each closed by the corresponding chunk-file's theorem - the
# dispatch's form needs the per-index theorems' names in the goal order.
with open(os.path.join(outdir, 'B5QS2Scan8s2Outer.lean'), 'w', encoding='utf-8', newline='\n') as f:
    f.write(outer)
print('B5QS2Scan8s2Outer.lean written (the dispatch draft - the per-index goals enumerate)')
