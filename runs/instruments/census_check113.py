s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['bounded arithmetic', 'provability', 'unprovability', 'godel', 'independence',
          'provably total', 'self provability', 'reflection principle', 'consistency strength',
          'proof complexity', 'extended frege', 'fege', 'cut elimination', 'ordinal analysis',
          'reverse mathematics']:
    print(w.ljust(28), s.count(w))
