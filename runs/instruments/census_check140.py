s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['axiom independence', 'independent axiom', 'minimal axiom', 'minimal sufficient',
          'sufficiency', 'generating set', 'linear independence', 'matroid',
          'minimal feature', 'redundant feature', 'basis', 'sensor placement',
          'observability', 'minimal sensor']:
    print(w.ljust(28), s.count(w))
