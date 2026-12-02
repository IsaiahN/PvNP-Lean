s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['head start', 'method transfer', 'reusable method', 'replay', 'overfitting to past',
          'curriculum', 'transfer learning', 'meta learning', 'skill abstraction',
          'case based reasoning', 'analogical transfer', 'reuse']:
    print(w.ljust(28), s.count(w))
