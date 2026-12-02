s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['lockstep', 'no order of rank', 'change of role', 'senior to the other',
          'neither generates anything alone', 'two kinds', 'alternation is the recursion',
          'indivisible', 'generating set must not contain', 'complementary pair',
          'duality', 'adjunction']:
    print(w.ljust(34), s.count(w))
