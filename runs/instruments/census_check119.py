s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['percolation', 'giant component', 'six degrees', 'small world', 'graph diameter',
          'reachability', 'connected component', 'spin glass', 'energy landscape',
          'sheaf', 'sheaves', 'fiber bundle', 'gluing', 'local to global', 'obstruction',
          'cohomology', 'natural transformation', 'adjunction', 'category theory',
          'network science', 'scale free', 'web of', 'adjacency']:
    print(w.ljust(24), s.count(w))
