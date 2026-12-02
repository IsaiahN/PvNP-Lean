s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['frey curve', 'modularity theorem', 'wiles', 'montgomery', 'dyson',
          'pair correlation', 'random matrix', 'bekenstein', 'holographic principle',
          'black hole entropy', 'relativization barrier', 'union surplus',
          'triangulation claim', 'undirected union']:
    print(w.ljust(26), s.count(w))
