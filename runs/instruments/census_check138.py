s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['persistent failure', 'flaky test', 'bug triage', 'recurring incident',
          'residual diagnostics', 'model criticism', 'anomaly persistence',
          'persistent anomaly', 'shrinking test', 'habitual term', 'error plateau',
          'stuck measurement', 'flat residual']:
    print(w.ljust(28), s.count(w))
