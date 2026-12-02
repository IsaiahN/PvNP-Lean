s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['reachability analysis', 'dead code', 'unreachable state', 'static analysis',
          'counterfactual', 'but for', 'contrastive explanation', 'necessary condition',
          'retrosynthesis', 'synthetic accessibility', 'discoverability', 'hindsight',
          'ex ante', 'what would have had', 'white box']:
    print(w.ljust(28), s.count(w))
