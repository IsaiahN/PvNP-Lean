s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['defeat', 'undercutting', 'argumentation', 'retraction', 'withdrawn', 'deprecated',
          'proof assistant library', 'axiom withdrawal', 'superseded', 'standing',
          'compose over', 'composability', 'library growth', 'antichecker hypothesis',
          'refutation', 'refusing term']:
    print(w.ljust(26), s.count(w))
