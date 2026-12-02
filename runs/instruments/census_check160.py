s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['unary operator', 'refusal of a claim', 'cannot refuse', 'only ever accumulate',
          'negation closure', 'complement closure', 'open price', 'cost of negation',
          'intuitionistic', 'constructive negation', 'logical complement', 'not gate']:
    print(w.ljust(28), s.count(w))
