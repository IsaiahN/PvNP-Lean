s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['active learning', 'sequential experimental design', 'information gain',
          'ensemble diversity', 'error correlation', 'bagging', 'correlated errors',
          'homotopy', 'continuation method', 'numerical continuation', 'bracket',
          'fixed point iteration', 'contraction', 'convergence rate', 'stagnation',
          'handoff', 'chain of custody']:
    print(w.ljust(30), s.count(w))
