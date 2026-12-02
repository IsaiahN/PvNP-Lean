s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['falsifiability', 'falsifiable', 'popper', 'testability', 'refutability',
          'conventionalism', 'ad hoc hypothesis', 'immunization', 'unfalsifiable',
          'operationism', 'convention', 'violable', 'defeasible']:
    print(w.ljust(24), s.count(w))
