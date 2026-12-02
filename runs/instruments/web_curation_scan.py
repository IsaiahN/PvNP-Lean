import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('THEOREM_CLASS_CENSUS.md').read_text(encoding='utf-8')
print('census size:', len(s.splitlines()), 'lines')

# the satellite-typing scan: which classes/entries carry CONSTRAINT-SHAPED theorems?
# the satellite categories for the theorem-web:
CATS = {
    'volume/counting bounds': r'(volume|counting|sphere.covering|lower bound.*size|size.*lower bound)',
    'inapproximability': r'(inapproximab|approximation.*resist|no.*approximation|hard to approximat)',
    'structural invariants': r'(invariant|structure theorem|canonical|decomposition theorem)',
    'class membership': r'(exptime|pspace|bpp|ptime|np.hard|np.complete|complete for)',
    'duality structure': r'(dual|duality|lp|minimax|min.max)',
    'circuit lower bounds': r'(circuit.*lower|lower.*circuit|ac0|ac.zero|switching lemma)',
    'code/coding bounds': r'(covering code|coding bound|code size|sphere packing|hamming bound)',
    'entropy/information': r'(entropy|information.theoret|kl.divergence|mutual information)',
}
lines = s.splitlines()
hits = {k: [] for k in CATS}
for i, l in enumerate(lines):
    ll = l.lower()
    for k, pat in CATS.items():
        if re.search(pat, ll):
            hits[k].append((i + 1, l.strip()[:100]))
print()
for k, v in hits.items():
    print(f'=== {k}: {len(v)} hits ===')
    for i, l in v[:4]:
        print(f'   L{i}: {l}')
