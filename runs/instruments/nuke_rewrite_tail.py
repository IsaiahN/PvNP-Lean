import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/Rung12w.lean')
s = p.read_text(encoding='utf-8')

# nuke everything from the tree-proof docstring onward (the whole corrupted tail)
i = s.find('/-- THE TREE PROOF')
assert i != -1, 'tail anchor'
s = s[:i].rstrip() + '\n'

AND = '\u2227'
chunks = [str(k * 2048) for k in range(32)]
conj_lines = []
for k, off in enumerate(chunks):
    prefix = '    ' + ('  ' if 0 < k < 32 else '')
    conn = '' if k == 0 else (AND + ' ')
    conj_lines.append(f"{prefix}{conn}(allW12 11 {off} = true)")

tail = f'''

/-- THE UPGRADED RECEIPT (the conjunction form, run 267): the full scan stated as the 32
chunk-theorems AND-composed - the definition side-steps the tree-unfolding problem
entirely: the DFS-ordered rw's descend past the fuel-11 chunk level (the goal-display
showed the wCheck12 fuel-0 leaves), so the proof-by-unfolding needs the 65,536-leaf
evaluation - the mega-rfl's memory problem again. The conjunction form's proof is
trivial chunk-introduction. -/
def ReceiptRung12wFull : Prop :=
{chr(10).join(conj_lines)}

theorem receipt_scan_rung12w_full : ReceiptRung12wFull := by
  simp [wchunk12_0, wchunk12_1, wchunk12_2, wchunk12_3, wchunk12_4, wchunk12_5,
        wchunk12_6, wchunk12_7, wchunk12_8, wchunk12_9, wchunk12_10, wchunk12_11,
        wchunk12_12, wchunk12_13, wchunk12_14, wchunk12_15, wchunk12_16, wchunk12_17,
        wchunk12_18, wchunk12_19, wchunk12_20, wchunk12_21, wchunk12_22, wchunk12_23,
        wchunk12_24, wchunk12_25, wchunk12_26, wchunk12_27, wchunk12_28, wchunk12_29,
        wchunk12_30, wchunk12_31]
'''
s = s.rstrip() + tail
p.write_text(s, encoding='utf-8')
print('tail nuked and rewritten with direct AND chars')
