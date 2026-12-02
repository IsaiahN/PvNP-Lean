s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['round trip', 'abstraction', 'concretization', 'concretisation', 'galois',
          'abstract interpretation', 'coarser description', 'lossy', 'back translation',
          'reversibility', 'lossless', 'roundtrip', 'cannot hold', 'going up',
          'coming back', 'information loss', 'compression loss']:
    print(w.ljust(26), s.count(w))
