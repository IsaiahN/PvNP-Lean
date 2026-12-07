import sys, os
sys.stdout.reconfigure(encoding='utf-8')
LAD = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'

# ---------- 1. B5QFlat8s2.lean ----------
flat = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat8s2: the composition's membership bridge over the FULL flat
product (no eraseDups anywhere - the key insight banked here: List.all
over a list with duplicates = all over its dedup, the duplicates are
harmless, so the scan runs over the FULL 88,804-row flatMap product).
orPairs8s2 (the landed row-algebra def) IS that flat product; the
membership bridge is the landed cover8s2_rows_at mechanism verbatim
(the flatMap/map index decomposition - structural, no decides). NO P VS
NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- EVERY rest-class member's signature row is in the FULL flat product
(the landed coverage mechanism: the row-algebra's identity + the
flatMap/map index decomposition - structural). -/
theorem restRow_flat_mem (i j : Nat) (hi : i < censusClass8.length)
    (hj : j < censusClass8.length) :
    sigRow8s2 (restOf8s2 (i, j)) ∈ orPairs8s2 := by
  rw [sigRow8s2_restOf]
  rw [orPairs8s2]
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  apply List.mem_map.mpr
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  rfl

/-- The scan's per-pair extraction over the flat product (the Prep's
pFire_of_compat verbatim with the list being the flat product). -/
theorem pFire_of_compat_flat {hs rs : List Bool}
    (h1 : orPairs8s2.all (scanPred8s2p hs) = true)
    (hr : rs ∈ orPairs8s2)
    (hcomp : compat15fast hs rs = true) :
    pFire15 hs rs = true := by
  have h2 := List.all_eq_true.mp h1 rs hr
  unfold scanPred8s2p at h2
  rw [hcomp] at h2
  simpa using h2

end B5Q
'''
open(os.path.join(LAD, 'B5QFlat8s2.lean'), 'w', encoding='utf-8', newline='\n').write(flat)
print('B5QFlat8s2.lean', os.path.getsize(os.path.join(LAD, 'B5QFlat8s2.lean')))

# ---------- 2. the probe: Flat0 with ONE decide ----------
probe = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat0: the flat-product scan tables' FIRST decide (the probe - the
flat walk's cost measurement: the 88,804-row all over the constructed
product; the bool-compare class, no list-equality walks). NO P VS NP
CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_0 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 0)))) = true := by decide

end B5Q
'''
open(os.path.join(LAD, 'B5QFlat0.lean'), 'w', encoding='utf-8', newline='\n').write(probe)
print('B5QFlat0.lean (probe)')
