import sys
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
from pathlib import Path
import re
s = Path('TETHER_VPVNP_TRANSFER_RECORD.md').read_text(encoding='utf-8', errors='replace')
hits = [(m.start(), s[max(0, m.start()-60):m.start()+60].replace('\n', ' | ')) for m in re.finditer('[\u2014\u2013]', s)]
print('total em/en dashes in the record md:', len(hits))
for pos, ctx in hits[:12]:
    print(pos, repr(ctx))
# any in the new tail (the last 6000 chars)?
tail = s[-6000:]
print('dashes in the last 6000 chars (the Docs-5 window):', tail.count('\u2014') + tail.count('\u2013'))
