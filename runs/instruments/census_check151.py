s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['positive residual', 'live mass', 'unexplained variance', 'residual variance',
          'pose', 'positive part', 'excess', 'surprise', 'novelty detection',
          'one class', 'outlier detection', 'unexpected', 'prediction surprise']:
    print(w.ljust(26), s.count(w))
