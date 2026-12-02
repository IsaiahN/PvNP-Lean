s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['model selection', 'information criteria', 'branch and bound', 'pruning',
          'alpha beta', 'feature selection', 'ablation', 'knockout',
          'delta debugging', 'program slicing', 'minimization', 'reversible cut',
          ' Occam', 'nested model', 'false elimination']:
    print(w.ljust(28), s.count(w))
