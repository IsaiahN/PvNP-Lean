from pathlib import Path

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
lines = p.read_text(encoding='utf-8').split(chr(10))

# ledger region: between the METHOD/13 header and the Terminal receipt audit header
start = next(n for n, ln in enumerate(lines) if 'Imports from differing closures - METHOD/13 step 6' in ln)
end = next(n for n, ln in enumerate(lines) if start < n and 'Terminal receipt audit' in ln)

removed = []
kept = []
for n, ln in enumerate(lines):
    if start < n < end and ln.strip() == '],':
        removed.append(n + 1)
    else:
        kept.append(ln)

p.write_text(chr(10).join(kept), encoding='utf-8')
print('removed stray closers at lines:', removed)
print('row count now:', sum(1 for ln in kept[start:end-3] if ln.strip().startswith('[')))
