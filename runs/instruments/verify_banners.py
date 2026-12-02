import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

for f in ['problem_space_graph.html', 'p_np_venn.html', 'proto_instrument.html', 'why.html',
          'record.html', 'census.html', 'receipts.html', 'reversers.html', 'truth_table.html',
          'index.html']:
    s = Path(f).read_text(encoding='utf-8')
    banners = s.count('class="pvnp-banner"')
    sized = s.count('width="13" height="13"')
    ok = 'OK' if banners == 1 or (f == 'index.html' and banners >= 1) else 'CHECK'
    print(f'{f:28s} banners: {banners}  sized-SVGs: {sized}  {ok}')
