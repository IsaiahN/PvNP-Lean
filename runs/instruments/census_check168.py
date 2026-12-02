s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['lineage is the proof', 'not documentation', 'provenance is constitutive',
          'decidability before search', 'white box', 'reproducibility',
          'build lineage', 'content addressed', 'what could have been concluded']:
    print(w.ljust(30), s.count(w))
