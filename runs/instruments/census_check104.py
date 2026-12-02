s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['metamaterial', 'topology optimization', 'power electronics', 'photonic crystal',
          'nanophotonics', 'binary decision diagram', 'topological sort', 'union-find',
          'memoization', 'meet-in-the-middle', 'suffix array']:
    print(w.ljust(24), s.count(w))
