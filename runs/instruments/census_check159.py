s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['characterised residual', 'never the source', 'sufficient statistic',
          'federated', 'differential privacy', 'residual diagnostic',
          'gradient sharing', 'raw data', 'summary not']:
    print(w.ljust(26), s.count(w))
