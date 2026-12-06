import io, re, sys
sys.stdout.reconfigure(encoding='utf-8')

SRC = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2Base.lean'
DUMP = r'C:\Users\Admin\Desktop\decode\LeanReceipts\orPairs8s2Full.txt'
OUT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2BaseCLit.lean'

# the 88804 dumped rows -> literal text (2-space indent, banked style)
rows = []
with open(DUMP, encoding='utf-8') as f:
    for line in f:
        line = line.strip()
        if line:
            rows.append([x == 'true' for x in line.split()])
assert len(rows) == 88804, len(rows)
assert all(len(r) == 16 for r in rows)

def row_lit(r):
    return '  [' + ', '.join('true' if b else 'false' for b in r) + ']'

full_lit = ',\n'.join(row_lit(r) for r in rows)
# the outer list brackets: first row opens [[, last row closes ]]
full_lit = full_lit[:3] + '[' + full_lit[3:]
full_lit = full_lit + ']'

# restRows8s2D's body VERBATIM from the killed file (byte-identical bank)
txt = open(SRC, encoding='utf-8-sig').read()
m = re.search(r'def restRows8s2D : List \(List Bool\) :=\n(.*?)\n\n/-- The banked rows', txt, re.S)
assert m, 'restRows8s2D body not found'
rest_body = m.group(1)

hdr = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra

/- B5QS2Datum8s2BaseCLit: the 8s2 window's BANKED LITERALS (the
Datum8s2BaseC recovery's data layer). orPairs8s2Lit = the 88804-row
OR-closure, dumped by the interpreter probe (BaseCProbe0) and banked as
the constructor-form literal (the kernel-sharing law: O(1) re-reference);
the kernel tie-in decide lives in the BaseC chunk files. restRows8s2D =
the banked 1720-row dedup (byte-identical to the killed
B5QS2Datum8s2Base.lean's bank). NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The OR-closure's 88804 rows, banked as the literal (the
interpreter-dumped ground truth; the kernel check orPairs8s2_eq_lit in
the BaseC chunk files ties it to the definition). -/
def orPairs8s2Lit : List (List Bool) :=
'''

mid = '''

/-- THE BANKED DEDUPED REST ROWS at the 8s2 window (the OR-closure's 1720
distinct rows - the restGroups8s2 domain's value-dedup, banked as the
literal and kernel-checked against orPairs8s2's dedup in the BaseC chunk
files). -/
def restRows8s2D : List (List Bool) :=
'''

tail = '''

/-- The banked rows' length (the probe's measured 1720). -/
theorem restRows8s2D_len : restRows8s2D.length = 1720 := by decide

end B5Q
'''

with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
    f.write(hdr + full_lit + mid + rest_body + tail)
print('written', OUT)
import os
print('size', os.path.getsize(OUT))
# BOM check
head = open(OUT, 'rb').read(4)
print('head bytes:', head)
