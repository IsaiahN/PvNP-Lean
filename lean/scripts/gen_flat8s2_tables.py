import sys, os
sys.stdout.reconfigure(encoding='utf-8')
LAD = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'

NHEAD = 298
per_file = 38
for fi in range(8):
    lo, hi_ = fi * per_file, min((fi + 1) * per_file, NHEAD)
    thms = []
    for k in range(lo, hi_):
        thms.append('theorem scanFlat_per_%d : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 %d)))) = true := by decide' % (k, k))
    imp = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat%d: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

''' % fi
    open(os.path.join(LAD, 'B5QFlat%d.lean' % fi), 'w', encoding='utf-8', newline='\n').write(
        imp + '\n\n'.join(thms) + '\n\nend B5Q\n')
    print('B5QFlat%d.lean' % fi, hi_ - lo, 'decides')

# ---------- the dispatch: B5QFlatOuter.lean ----------
branches = '\n'.join('  · exact scanFlat_per_%d' % k for k in range(NHEAD))
outer = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep
import LeanReceipts.B5QFlat0
import LeanReceipts.B5QFlat1
import LeanReceipts.B5QFlat2
import LeanReceipts.B5QFlat3
import LeanReceipts.B5QFlat4
import LeanReceipts.B5QFlat5
import LeanReceipts.B5QFlat6
import LeanReceipts.B5QFlat7

/- B5QFlatOuter: the flat-product scan's dispatch (the Prep's
scanInner_of_mem pattern verbatim, re-pointed to the flat tables): a
census member's head row's scan follows from its index's per-head
decide. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The scan's per-head form at a census member (the flat-product
route's dispatch - the 298-way index dispatch). -/
theorem scanFlat_of_mem (g : MidRich) (hg : g ∈ censusClass8) :
    orPairs8s2.all (scanPred8s2p (censusRow8s2 g)) = true := by
  obtain ⟨i, hi, hgi⟩ := mem_atG hg
  rw [← hgi]
  have h298 : i < 298 := by rw [census8_len] at hi; exact hi
  interval_cases i
''' + branches + '''

end B5Q
'''
open(os.path.join(LAD, 'B5QFlatOuter.lean'), 'w', encoding='utf-8', newline='\n').write(outer)
print('B5QFlatOuter.lean', os.path.getsize(os.path.join(LAD, 'B5QFlatOuter.lean')))
