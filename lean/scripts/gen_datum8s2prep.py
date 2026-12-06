import re, sys
sys.stdout.reconfigure(encoding='utf-8')

MINT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2.lean'
KILLED = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2Base.lean'
OUT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2Prep.lean'

mint = open(MINT, encoding='utf-8').read()
killed = open(KILLED, encoding='utf-8-sig').read()

# --- the verbatim restRows8s2D literal body from the killed original ---
m = re.search(r'def restRows8s2D : List \(List Bool\) :=\n(.*?)\n\n/-- The banked rows', killed, re.S)
assert m, 'restRows8s2D body not found in killed file'
lit_body = m.group(1)

# --- the scan-pred defs verbatim from the killed original (compat15fast, pFire15, scanPred8s2p) ---
defs_m = re.search(r'(/-- The 15-point pair compatibility.*?)/-- THE BANKED DEDUPED REST ROWS', killed, re.S)
assert defs_m, 'scan-pred defs not found'
pred_defs = defs_m.group(1).rstrip('\n')

# --- extract the mint's declarations by docstring-block ---
# split into blocks: each starts at a '/-- ' docstring line (or right after the
# set_option block); a block = docstring + the following declaration
body = mint.split('theorem ProdDodgeFree8s2_proof')[0]  # drop the final proof
# namespace prelude: everything up to the first '/-- ' after the set_options
first_doc = body.index('/-- ')
prelude = body[:first_doc]
decls_txt = body[first_doc:]

blocks = re.split(r'\n(?=/-- )', decls_txt)

INCLUDE = set([
    'cert8s2_len15', 'getD_eq_getElemprime', 'censusRow_len', 'sigRow_len',
    'censusRow_getD', 'censusRow_getD_p8', 'sigRow_getD', 'sigRow_getD_p8',
    'compat15_bridge', 'mem_restClass8s2', 'pFire_of_compat', 'scanInner_of_mem',
] + ['scanInner8s2p_per_%d' % i for i in range(298)])
EXCLUDE = {'restRow_mem', 'ProdDodgeFree8s2_proof'}

kept = []
skipped = []
for b in blocks:
    names = re.findall(r'(?:theorem|def)\s+([A-Za-z0-9_\'!?]+)', b)
    top = None
    for n in names:
        if n in INCLUDE:
            top = n
            break
        if n in EXCLUDE:
            top = n
            break
    if top is None:
        skipped.append(names[:1])
        continue
    if top in INCLUDE:
        kept.append(b)
    else:
        skipped.append([top])

print('kept blocks:', len(kept), 'skipped:', skipped[:6], 'total skipped', len(skipped))
got = set()
for b in kept:
    for n in re.findall(r'(?:theorem|def)\s+([A-Za-z0-9_\'!?]+)', b):
        got.add(n)
missing = INCLUDE - got
print('missing from INCLUDE:', sorted(missing)[:8], 'count', len(missing))

# --- fix the mint's latent slot-lemma bug: the length side-goal must be
# proven BEFORE the unfold (else rw [censusRow_len]/[sigRow_len] finds no
# pattern) ---
joined = '\n'.join(kept)

fixes = [
    ('''    (censusRow8s2 g).getD k false = midEvalR g (cert8s2.getD k []) := by
  unfold censusRow8s2
  rw [getD_eq_getElemprime (by rw [censusRow_len]; omega)]
  simp [List.getElem_append, List.getElem_map, hk, cert8s2_len15, getD_eq_getElemprime]''',
     '''    (censusRow8s2 g).getD k false = midEvalR g (cert8s2.getD k []) := by
  have hlen : k < (censusRow8s2 g).length := by rw [censusRow_len]; omega
  rw [getD_eq_getElemprime hlen,
    getD_eq_getElemprime (by rw [cert8s2_len15]; omega)]
  simp [censusRow8s2, List.getElem_append, List.getElem_map, hk, cert8s2_len15]'''),
    ('''    (censusRow8s2 g).getD 15 false = midEvalR g p8 := by
  unfold censusRow8s2
  rw [getD_eq_getElemprime (by rw [censusRow_len]; omega)]
  simp [List.getElem_append, cert8s2_len15]''',
     '''    (censusRow8s2 g).getD 15 false = midEvalR g p8 := by
  have hlen : 15 < (censusRow8s2 g).length := by rw [censusRow_len]; omega
  rw [getD_eq_getElemprime hlen]
  simp [censusRow8s2, List.getElem_append, cert8s2_len15]'''),
    ('''    (sigRow8s2 r).getD k false = evalRich r (cert8s2.getD k []) := by
  unfold sigRow8s2
  rw [getD_eq_getElemprime (by rw [sigRow_len]; omega)]
  simp [List.getElem_append, List.getElem_map, hk, cert8s2_len15, getD_eq_getElemprime]''',
     '''    (sigRow8s2 r).getD k false = evalRich r (cert8s2.getD k []) := by
  have hlen : k < (sigRow8s2 r).length := by rw [sigRow_len]; omega
  rw [getD_eq_getElemprime hlen,
    getD_eq_getElemprime (by rw [cert8s2_len15]; omega)]
  simp [sigRow8s2, List.getElem_append, List.getElem_map, hk, cert8s2_len15]'''),
    ('''    (sigRow8s2 r).getD 15 false = evalRich r p8 := by
  unfold sigRow8s2
  rw [getD_eq_getElemprime (by rw [sigRow_len]; omega)]
  simp [List.getElem_append, cert8s2_len15]''',
     '''    (sigRow8s2 r).getD 15 false = evalRich r p8 := by
  have hlen : 15 < (sigRow8s2 r).length := by rw [sigRow_len]; omega
  rw [getD_eq_getElemprime hlen]
  simp [sigRow8s2, List.getElem_append, cert8s2_len15]'''),
    ('''  exact ⟨i, List.mem_range.mp hi, j, List.mem_range.mp hj, hrk⟩''',
     '''  exact ⟨i, j, List.mem_range.mp hi, List.mem_range.mp hj, hrk⟩'''),
]
for old, new in fixes:
    cnt = joined.count(old)
    print('fix pattern count:', cnt)
    assert cnt == 1, (cnt, old[:60])
    joined = joined.replace(old, new)
kept = joined.split('\n/-- ')  # re-split for the rename pass
kept = ['/-- ' + b if i > 0 else b for i, b in enumerate(kept)]

# --- the rename: restRows8s2D -> restRows8s2DL (word boundary) ---
renamed = []
for b in kept:
    renamed.append(re.sub(r'\brestRows8s2D\b', 'restRows8s2DL', b))
count = sum(b.count('restRows8s2DL') for b in renamed)
print('renamed occurrences:', count)

hdr = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.Block5q

/- B5QS2Datum8s2Prep: the datum mint's HEAVY part split out (the
fast-path split): the banked deduped rest rows as the LOCAL literal
(restRows8s2DL, byte-verbatim from the killed B5QS2Datum8s2Base.lean's
bank) plus the mint's whole decide apparatus (the 298 per-head decides,
the dispatch, the bridges and slot lemmas) over that local literal. The
bridge to the BaseC-composed bank (restRows8s2D = restRows8s2DL) lives
in the final mint. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

'''

lit_def = '''/-- THE BANKED DEDUPED REST ROWS at the 8s2 window as the LOCAL literal
(the OR-closure's 1720 distinct rows - byte-verbatim from the killed
B5QS2Datum8s2Base.lean's bank; the bridge to the BaseC-composed bank is
restRows8s2D = restRows8s2DL in the final mint). -/
def restRows8s2DL : List (List Bool) :=
''' + lit_body + '\n'

with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
    f.write(hdr + pred_defs + '\n\n' + lit_def + '\n' + '\n'.join(renamed) + '\n\nend B5Q\n')

import os
print('written', OUT, os.path.getsize(OUT))
raw = open(OUT, 'rb').read(4)
print('head bytes:', raw)
