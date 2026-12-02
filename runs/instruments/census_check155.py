s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['two currencies', 'bits price', 'actions price', 'logical depth',
          'description length versus', 'generation versus recognition', 'finding versus checking',
          'query complexity', 'sample complexity', 'verification cost',
          'witness size', 'proof length', 'summing them', 'test budget',
          'cost to settle', 'do not add']:
    print(w.ljust(28), s.count(w))
