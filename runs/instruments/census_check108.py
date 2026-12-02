s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['held-out test', 'benchmark contamination', 'test set leakage', 'data leakage',
          'blinding', 'double-blind', 'outcome assessor', 'result-blind review', 'red team',
          'black-box testing', 'feature flag', 'dead code', 'observability', 'telemetry',
          'acceptance sampling', 'falsifier', 'held out']:
    print(w.ljust(28), s.count(w))
