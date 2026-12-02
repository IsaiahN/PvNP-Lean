s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['isomerism', 'silver fulminate', 'same composition different properties',
          'entity relationship', 'graph database', 'schema', 'relationship type',
          'abstract syntax tree', 'bag of words', 'compositionality',
          'connective', 'modal scope', 'typed relation', 'bond']:
    print(w.ljust(32), s.count(w))
