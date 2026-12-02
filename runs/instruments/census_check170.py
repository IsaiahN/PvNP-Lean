s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['product not a checklist', 'minting nothing', 'nothing wrong with its minting',
          'any one at zero', 'acceptance test is a bargain', 'explains everything by saying nothing',
          'one occasion perfectly', 'three guards']:
    print(w.ljust(34), s.count(w))
