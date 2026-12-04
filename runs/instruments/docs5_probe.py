import sys
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
from pathlib import Path
s = Path('index.html').read_text(encoding='utf-8')
print('len', len(s))
print('523 stamped:', '523 stamped runs' in s, '| Runs 106-523:', 'Runs 106-523' in s)
for t in ['Block5k', 'Block5m', 'Block5n', 'Block5o', 'Block5r', 'Block5p', 'Block5q2', 'Block5s',
          'Block5t', 'Block5u', 'Corrected Intersection', 'Batch-Split', 'Growth-Law',
          'SelDag Breakdown', 'intersection_correct.json', 'rung_n16_results.jsonl.batched.jsonl',
          'growth_law_reformulation.json', 'seldag_breakdown.json', 'dag_supply',
          'dnf_intersection', 'batch_split']:
    print(t, ':', t in s)
print('braces:', '{s+0.5, s+1}' in s)
print('em/en dash:', ('\u2014' in s) or ('\u2013' in s))
print('card count:', s.count('class="card"'))
