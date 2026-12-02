s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['closure is idempotent', 'underivable in principle', 'unreachable at budget',
          'wrong atom', 'more search not another atom', 'union surplus',
          'independence is one quantity read twice', 'cannot certify own limit',
          'importing against a budget']:
    print(w.ljust(34), s.count(w))
