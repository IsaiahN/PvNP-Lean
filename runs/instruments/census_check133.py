s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['working memory slot', 'object slot', 'attention slot', 'slot based',
          'fault detection', 'residual generator', 'fault isolation', 'masking',
          'slice based', 'worst group', 'subgroup error', 'disaggregation',
          'simpson paradox', 'aggregation bias', 'ecological fallacy',
          'per sensor residual', 'global error']:
    print(w.ljust(28), s.count(w))
