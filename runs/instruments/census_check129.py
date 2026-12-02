s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['systematic review', 'pico', 'preregistered search', 'search protocol',
          'differential diagnosis', 'premature closure', 'availability bias',
          'information need', 'query formulation', 'selectivity estimation',
          'pattern matching versus search', 'one pass check', 'describe effect not cause',
          'post hoc inclusion criteria']:
    print(w.ljust(30), s.count(w))
