s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['induction', 'invariant', 'fixed point', 'universal quantifier', 'forall',
          'coverage', 'soundness completeness', 'completeness proof', 'totality',
          'generalization from samples', 'uniform convergence', 'probably approximately correct',
          'pac learning', 'no free lunch', 'compressibility', 'minimum description length']:
    print(w.ljust(32), s.count(w))
