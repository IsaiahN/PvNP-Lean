s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['super resolution', 'deconvolution', 'adaptive optics', 'diffraction limit',
          'null result', 'negative result', 'file drawer', 'publication bias',
          'sensitivity specificity', 'roc curve', 'confirmatory test', 'screening',
          'neptune', 'prediction before observation', 'residual as reading',
          'proto instrument', 'wandering point']:
    print(w.ljust(30), s.count(w))
