s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['logical pluralism', 'inclusive exclusive or', 'supervaluation', 'vagueness',
          'operational definition', 'bridgman', 'definition dispute', 'contested concept',
          'planet definition', 'two senses', 'term ambiguity', 'standards dispute',
          'terminology dispute', 'contract ambiguity', 'open item', 'sense disagreement']:
    print(w.ljust(28), s.count(w))
