s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['forward model', 'generative model', 'state estimation', 'observer',
          'kalman filter', 'prediction error', 'residual as aim', 'active inference',
          'belief not observation', 'model based control', 'internal model',
          'expected versus actual', 'efference copy']:
    print(w.ljust(26), s.count(w))
