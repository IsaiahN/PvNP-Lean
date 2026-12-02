s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['auditor rotation', 'partner rotation', 'auditor independence', 'group sequential',
          'alpha spending', 'interim analysis', 'data monitoring committee', 'red team',
          'sortition', 'citizen assembly', 'panel refresh', 'rotating panel',
          'independence decay', 'checker drift', 'benchmark renewal', 'fresh holdout']:
    print(w.ljust(26), s.count(w))
