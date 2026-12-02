s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['belief updating', 'bayesian belief', 'prior likelihood', 'inherited prior',
          'confirmation bias', 'polarization', 'same evidence different conclusion',
          'inductive bias', 'weighting', 'belief formation', 'predictive processing',
          'free energy principle', 'precision weighting']:
    print(w.ljust(30), s.count(w))
