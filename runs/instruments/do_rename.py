import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# 1. the file-move
old = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
new = Path('LeanReceipts/LeanReceipts/Rung12Assembly.lean')
assert old.exists()
s = old.read_text(encoding='utf-8')
# the module-doc touch: the rename-note
s = s.replace('import LeanReceipts.Rung12w',
              'import LeanReceipts.Rung12w\n\n-- The s=12 WITNESS receipt\'s assembly (renamed from ScratchS.lean, run 235).', 1)
new.write_text(s, encoding='utf-8')
old.unlink()
print('renamed ScratchS.lean -> Rung12Assembly.lean')

# 2. the references
for f in ['LeanReceipts/LeanReceipts/CheckS12.lean']:
    p = Path(f)
    if p.exists():
        t = p.read_text(encoding='utf-8')
        t = t.replace('import LeanReceipts.ScratchS', 'import LeanReceipts.Rung12Assembly')
        p.write_text(t, encoding='utf-8')
        print(f'{f}: import updated')

# the record's mentions: the historical stamps keep the old name (the honest history);
# only the current-queue references change - none scripted.
print('rename done (the record\'s historical mentions kept as history)')
