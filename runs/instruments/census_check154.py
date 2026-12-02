s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['isomerism', 'isomer', 'same ingredients', 'same composition', 'bond type',
          'typed relation', 'recorded half', 'arrangement is the substance',
          'structure activity', 'canonical smiles', 'molecular graph',
          'operator cost', 'grammar compression', 'dependency parse',
          'same words different', 'ingredients']:
    print(w.ljust(28), s.count(w))
