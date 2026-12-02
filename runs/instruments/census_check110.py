s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['proof checker', 'proof assistant', 'independent verification', 'certified computation',
          'compiler verification', 'formal verification', 'proof carrying', 'verified software',
          'checker outside', 'external verifier', 'refutation', 'falsifier', 'counterexample generator',
          'model checking', 'separation logic', 'dependent types', 'coq', 'lean theorem prover']:
    print(w.ljust(28), s.count(w))
