s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['interactive proof', 'ip equals pspace', 'mip', 'derandomization',
          'hardness vs randomness', 'average case', 'pessiland', 'one-way function',
          'contact with a frame']:
    print(w.ljust(28), s.count(w))
