import re, sys
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
from pathlib import Path
s = Path('TETHER_VPVNP_TRANSFER_RECORD.md').read_text(encoding='utf-8', errors='replace')
# find each RUN n heading position
runs = [(m.group(1), m.start()) for m in re.finditer(r'RUN (\d+) - ', s)]
nums = [int(n) for n,_ in runs]
print('runs found:', len(nums), 'first', nums[0], 'last', nums[-1])
want = set(range(498, 523))
starts = {int(n): st for n, st in runs if int(n) in want}
for n in sorted(starts):
    st = starts[n]
    # end = next RUN heading after st
    nxt = [st2 for n2, st2 in runs if st2 > st]
    end = min(nxt) if nxt else len(s)
    body = s[st:end]
    print('='*20, 'RUN', n, '='*20)
    print(body[:2600])
