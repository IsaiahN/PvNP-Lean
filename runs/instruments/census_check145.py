s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['wicked problem', 'problem structuring', 'problem decomposition',
          'factorial design', 'interaction effect', 'negative transfer',
          'multi task', 'competing constraints', 'requirement conflict',
          'tradeoff', 'conflicting objectives', 'subproblem']:
    print(w.ljust(28), s.count(w))
