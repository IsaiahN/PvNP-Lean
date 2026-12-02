s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['abelian sandpile', 'self organized criticality', 'power law', 'critical exponent',
          'universality class', 'renormalization group', 'percolation threshold',
          'phase transition', 'sandpile', 'avalanche']:
    print(w.ljust(28), s.count(w))
