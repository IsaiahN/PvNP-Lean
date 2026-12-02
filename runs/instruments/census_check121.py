s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['hitting set', 'expander', 'randomness extractor', 'error correcting code',
          'coreset', 'epsilon net', 'covering design', 'discrepancy', 'catalyst',
          'self reducibility', 'witness extraction', 'bounded arithmetic', 'herbrand',
          'counterexample guided', 'abstraction refinement', 'property testing',
          'sketch', 'compressed sensing', 'lossless condenser', 'explicit construction']:
    print(w.ljust(28), s.count(w))
