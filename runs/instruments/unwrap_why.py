from pathlib import Path

# unwrap WHY.md: merge the hard-wrapped lines into one line per paragraph
p = Path('WHY.md')
s = p.read_text(encoding='utf-8')
out = []
para = []
for raw in s.split('\n'):
    st = raw.strip()
    if st.startswith('#') or st.startswith('-') or not st:
        if para:
            out.append(' '.join(para))
            para = []
        out.append(raw)
    else:
        para.append(st)
if para:
    out.append(' '.join(para))
p.write_text('\n'.join(out), encoding='utf-8')
print('WHY.md unwrapped')

# the same for the receipts-guide? - the LeanReceipts/README: the lists dominate - skip
