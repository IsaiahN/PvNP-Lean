s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['curiosity', 'intrinsic motivation', 'novelty search', 'curiosity driven',
          'learning progress', 'compressible', 'large and compressible',
          'density', 'quality diversity', 'innovation', 'search for interestingness']:
    print(w.ljust(28), s.count(w))
