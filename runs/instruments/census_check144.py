s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['logistic map', 'sensitive dependence', 'lyapunov exponent', 'chaotic',
          'pseudorandom generator', 'iterated map', 'strange attractor',
          'coarse graining', 'renormalization', 'coarse grained', 'entropy production',
          'lindenmayer', 'recursive', 'alternation']:
    print(w.ljust(28), s.count(w))
