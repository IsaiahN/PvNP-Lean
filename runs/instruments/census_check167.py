s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['install what can be violated', 'falsifiable', 'saturated metric',
          'unreachable is a verdict', 'no instrument', 'detection limit',
          'violation slot', 'refutation', 'counterexample', 'error budget']:
    print(w.ljust(28), s.count(w))
