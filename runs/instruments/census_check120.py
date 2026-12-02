s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['conservative extension', 'definitional extension', 'proof theoretic strength',
          'minimum description length', 'kolmogorov complexity', 'model selection',
          'bayesian information criterion', 'concept formation', 'word learning',
          'vocabulary growth', 'term minting', 'interactive proof', 'advice',
          'oracle', 'circuit complexity', 'reducibility', 'verifier certificate',
          'refusing term', 'theory change', 'paradigm shift']:
    print(w.ljust(30), s.count(w))
