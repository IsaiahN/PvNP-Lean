import re, sys
sys.stdout.reconfigure(encoding='utf-8')

MINT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2.lean'
txt = open(MINT, encoding='utf-8').read()

# extract the two kept declarations (docstring + theorem) by block split
body = txt[txt.index('/-- ', txt.index('set_option')):]
blocks = re.split(r'\n(?=/-- )', body)
kept = []
for b in blocks:
    if re.search(r'theorem restRow_mem\b', b) or re.search(r'theorem ProdDodgeFree8s2_proof\b', b):
        kept.append(b)
assert len(kept) == 2, len(kept)
rest_row = next(b for b in kept if 'restRow_mem' in b)
proof = next(b for b in kept if 'ProdDodgeFree8s2_proof' in b)

# the DL-bridge inside the final proof: hmem's membership must read the
# Prep's restRows8s2DL (the banked bridge is literal-vs-literal, one cheap
# decide)
old = '''  have hmem : sigRow8s2 (restOf8s2 (i, j)) ∈ restRows8s2D := restRow_mem hi hj'''
new = '''  have hmem : sigRow8s2 (restOf8s2 (i, j)) ∈ restRows8s2D := restRow_mem hi hj
  rw [restRows8s2D_eq_bridge] at hmem'''
assert proof.count(old) == 1, proof.count(old)
proof = proof.replace(old, new)

hdr = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Datum8s2Prep
import LeanReceipts.B5QS2Datum8s2BaseC
import LeanReceipts.Block5q

/- B5QS2Datum8s2: THE 8s2 WINDOW'S DATUM, THE VACUITY ROUTE LANDED (the
recovered mint: the decide apparatus lives in B5QS2Datum8s2Prep - the
298 per-head decides over the banked deduped rest rows as the local
literal restRows8s2DL - and the bank's kernel check
restRows8s2D_eq lives in B5QS2Datum8s2BaseC's chunked LADDER; this
module carries the two bridge theorems and the final composition).
The datum: ProdDodgeFree8s2 = every cert-correct census-product pair
errs at the entering point p8. The kernel is the arbiter. NO P VS NP
CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The two banks are the same rows (literal-vs-literal, one cheap
decide: the BaseC-composed bank vs the Prep's local literal). -/
theorem restRows8s2D_eq_bridge : restRows8s2D = restRows8s2DL := by decide

'''

out = hdr + rest_row.rstrip('\n') + '\n\n' + proof.rstrip('\n') + '\n\nend B5Q\n'
open(MINT, 'w', encoding='utf-8', newline='\n').write(out)
raw = open(MINT, 'rb').read()
print('mint rewritten', len(out), 'BOM:', raw[:3] == b'\xef\xbb\xbf')
print('lines:', out.count('\n'))
