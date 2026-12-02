s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['conformal prediction', 'out of distribution detection', 'selective prediction',
          'abstention', 'calibration of uncertainty', 'two sample test', 'density ratio',
          'propensity score', 'instrumental variable', 'counterfactual', 'do calculus']:
    print(w.ljust(30), s.count(w))
