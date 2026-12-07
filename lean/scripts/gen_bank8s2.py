import sys, os
sys.stdout.reconfigure(encoding='utf-8')

LAD = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'
rows = []
with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\orPairs8s2Full.txt') as f:
    for line in f:
        line = line.strip()
        if line:
            rows.append(tuple(x == 'true' for x in line.split()))
N = len(rows); assert N == 88804

def erase_dups_first(l):
    s = set(); out = []
    for r in l:
        if r not in s:
            s.add(r); out.append(r)
    return out
def or_row(a, b):
    return tuple(x or y for x, y in zip(a, b))

diag = [rows[298 * i + i] for i in range(298)]
censusD = erase_dups_first(diag)
assert len(censusD) == 154
idx = {r: k for k, r in enumerate(censusD)}
dmap = [idx[diag[i]] for i in range(298)]
slices = [erase_dups_first([or_row(censusD[i], censusD[j]) for j in range(154)]) for i in range(154)]
concat = [r for sl in slices for r in sl]
assert len(concat) == 9317
assert erase_dups_first(concat) == erase_dups_first(rows)

def row_lit(r):
    return '  [' + ', '.join('true' if b else 'false' for b in r) + ']'
def lit_block(rs):
    t = ',\n'.join(row_lit(r) for r in rs)
    t = t[:3] + '[' + t[3:]
    return t + ']'

HDR_BASE = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

'''
HDR = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QBank8s2Rows

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

'''

# ---------- 1. B5QBank8s2Rows.lean ----------
rows_lean = HDR_BASE + '''/- B5QBank8s2Rows: the 8s2 bank's FIRST stage (the verified two-stage
dedup route): the DISTINCT census rows (the OR-closure's diagonal,
deduped in first-occurrence order - 154 rows, Python-verified) banked as
the literal, with the tie-in decide (the constructed 298-row eraseDups =
the literal) and the per-slice dedup definition + its structural
membership bridge. NO P VS NP CLAIM. -/

/-- THE DISTINCT CENSUS ROWS at the 8s2 window (the diagonal's
first-occurrence dedup - 154 rows; the kernel check is
censusRows8s2D_eq_lit below). -/
def censusRows8s2DLit : List (List Bool) :=
''' + lit_block(censusD) + '''

/-- The banked distinct-census-rows' length (Python-verified 154). -/
theorem censusRows8s2DLit_len : censusRows8s2DLit.length = 154 := by decide

/-- THE TIE-IN: the constructed distinct census rows ARE the banked
literal (the 298-row eraseDups - one cheap decide). -/
theorem censusRows8s2D_eq_lit : ((censusClass8.map censusRow8s2).eraseDups) = censusRows8s2DLit := by decide

/-- The k-slice's pair-rows' dedup: the OR-pairs of the k-th distinct
census row against every distinct census row, deduplicated. -/
def perSliceDedup (k : Nat) : List (List Bool) :=
  ((List.range 154).map (fun j => orRow (censusRows8s2DLit.getD k []) (censusRows8s2DLit.getD j []))).eraseDups

/-- The (k, j)-pair-row's membership in the k-slice's dedup (the
eraseDups membership's lift + the map's membership - structural). -/
theorem mem_slice_of_pair (k j : Nat) (hj : j < 154) :
    orRow (censusRows8s2DLit.getD k []) (censusRows8s2DLit.getD j []) ∈ perSliceDedup k := by
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  exact ⟨j, List.mem_range.mpr hj, rfl⟩

end B5Q
'''
open(os.path.join(LAD, 'B5QBank8s2Rows.lean'), 'w', encoding='utf-8', newline='\n').write(rows_lean)
print('B5QBank8s2Rows.lean', os.path.getsize(os.path.join(LAD, 'B5QBank8s2Rows.lean')))

# ---------- 2. B5QBank8s2CensusGet.lean ----------
get_thms = []
for i in range(298):
    get_thms.append('theorem censusRowGetD_%d : censusRow8s2 (atG censusClass8 %d) = censusRows8s2DLit.getD %d [] := by decide'
                    % (i, i, dmap[i]))
cidx_cases = '\n'.join('  | %d => %d' % (i, dmap[i]) for i in range(298))
dispatch = '\n'.join('  · exact censusRowGetD_%d' % i for i in range(298))
get_lean = HDR + '''/- B5QBank8s2CensusGet: the census gate's row-to-distinct-index identity
(the slice-head bridge's decides): each concrete census gate's row
equals the banked distinct-census-rows' entry at its Python-computed
distinct index, plus the dispatched applicate over the census length.
NO P VS NP CLAIM. -/

/-- The census gate's distinct index (the Python-computed d-map). -/
def censusDidxOf : Nat -> Nat
''' + cidx_cases + '''
  | _ => 0

''' + '\n\n'.join(get_thms) + '''

/-- The dispatched applicate: any census gate's row is the banked
distinct-census-rows' entry at its distinct index. -/
theorem censusRow_getD_lit (i : Nat) (hi : i < censusClass8.length) :
    censusRow8s2 (atG censusClass8 i) = censusRows8s2DLit.getD (censusDidxOf i) [] := by
  have h298 : i < 298 := by rw [census8_len] at hi; exact hi
  interval_cases i
''' + dispatch + '''

end B5Q
'''
open(os.path.join(LAD, 'B5QBank8s2CensusGet.lean'), 'w', encoding='utf-8', newline='\n').write(get_lean)
print('B5QBank8s2CensusGet.lean', os.path.getsize(os.path.join(LAD, 'B5QBank8s2CensusGet.lean')))

# ---------- 3. B5QBank8s2Slices0..3.lean ----------
per_file = 39
for fi in range(4):
    lo, hi_ = fi * per_file, min((fi + 1) * per_file, 154)
    thms = []
    for k in range(lo, hi_):
        thms.append('theorem bankSliceDedup_%d : perSliceDedup %d =\n    %s := by decide'
                    % (k, k, lit_block(slices[k]).replace('\n', '\n    ')))
    imp = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QBank8s2Rows

/- B5QBank8s2Slices%d: the per-slice dedup decides (stage 2's slices -
each proves the k-slice's eraseDups equals its Python-computed literal;
154 x 154 = 23,716 pair-rows per slice - the cheap decide class). NO P
VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

''' % fi
    open(os.path.join(LAD, 'B5QBank8s2Slices%d.lean' % fi), 'w', encoding='utf-8', newline='\n').write(
        imp + '\n\n'.join(thms) + '\n\nend B5Q\n')
    print('B5QBank8s2Slices%d.lean' % fi, hi_ - lo, 'decides')

# ---------- 4. B5QBank8s2Concat.lean ----------
concat_lean = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QBank8s2Rows

/- B5QBank8s2Concat: the 8s2 bank's FINAL stage: the per-slice dedups'
concatenation (the Python-verified 9,317 rows) whose eraseDups IS the
landed 1720-row bank (the one big decide - the two-stage route's whole
cost: 86.8M slot-comparisons, minutes). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The per-slice dedups' concatenation (154 slices, Python-verified
9,317 rows total). -/
def concat8s2 : List (List Bool) := (List.range 154).flatMap perSliceDedup

/-- THE BANK'S KERNEL CHECK (the two-stage route's landing): the
concatenation's dedup IS the landed 1720-row bank. -/
theorem concat8s2_eq_bank : concat8s2.eraseDups = restRows8s2D := by decide

end B5Q
'''
open(os.path.join(LAD, 'B5QBank8s2Concat.lean'), 'w', encoding='utf-8', newline='\n').write(concat_lean)
print('B5QBank8s2Concat.lean', os.path.getsize(os.path.join(LAD, 'B5QBank8s2Concat.lean')))

# ---------- 5. B5QBank8s2Mem.lean ----------
mem_lean = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QBank8s2Rows
import LeanReceipts.B5QBank8s2CensusGet
import LeanReceipts.B5QBank8s2Concat

/- B5QBank8s2Mem: the membership bridge the mint needs: every rest-class
member's signature row is IN the landed 1720-row bank - the structural
chain: the row-algebra's identity, the census gates' distinct-index
identity, the slice membership, the concatenation's flatMap membership,
and the eraseDups lifts. NO decides at all. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- EVERY rest-class member's signature row is in the landed bank (the
membership bridge - fully structural). -/
theorem restRow_mem_bank (i j : Nat) (hi : i < censusClass8.length)
    (hj : j < censusClass8.length) :
    sigRow8s2 (restOf8s2 (i, j)) ∈ restRows8s2D := by
  have h298i : i < 298 := by rw [census8_len] at hi; exact hi
  have h298j : j < 298 := by rw [census8_len] at hj; exact hj
  rw [sigRow8s2_restOf]
  rw [censusRow_getD_lit i h298i, censusRow_getD_lit j h298j]
  have h154i : censusDidxOf i < 154 := by
    interval_cases i <;> simp
  have h154j : censusDidxOf j < 154 := by
    interval_cases j <;> simp
  have hmem : orRow (censusRows8s2DLit.getD (censusDidxOf i) []) (censusRows8s2DLit.getD (censusDidxOf j) [])
      ∈ perSliceDedup (censusDidxOf i) := mem_slice_of_pair (censusDidxOf i) (censusDidxOf j) h154j
  apply List.mem_eraseDups.mpr
  rw [← concat8s2_eq_bank]
  apply List.mem_eraseDups.mpr
  rw [concat8s2]
  rw [List.mem_flatMap]
  exact ⟨censusDidxOf i, List.mem_range.mpr h154i, hmem⟩

end B5Q
'''
open(os.path.join(LAD, 'B5QBank8s2Mem.lean'), 'w', encoding='utf-8', newline='\n').write(mem_lean)
print('B5QBank8s2Mem.lean', os.path.getsize(os.path.join(LAD, 'B5QBank8s2Mem.lean')))
