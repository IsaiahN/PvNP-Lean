s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['worst-case to average-case', 'average case reduction', 'random self-reducibility',
          'random self reduction', 'distributional reduction', 'distributional inverter',
          'hardness amplification', 'xor lemma', 'impagliazzo hard core', 'levin theorem',
          'boosting', 'weak to strong learner', 'structure preserving reduction',
          'isomorphism theorem', 'many-one reduction', 'turing reduction']:
    print(w.ljust(32), s.count(w))
