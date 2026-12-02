s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['ground maintainer', 'pspace', 'npspace', 'space hierarchy',
          'savitch', 'quantifier alternation', 'polynomial space',
          'anchor author', 'negligible', 'equal enough', 'equivalent',
          'what a verifier may not', 'ground condition', 'gm']:
    print(w.ljust(26), s.count(w))
