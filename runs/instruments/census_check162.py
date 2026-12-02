s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['two states never bond', 'not space-time but', 'across the two kinds',
          'state structure state', 'gradient over space', 'gradient over time',
          'time space tradeoff', 'dimensional analysis', 'conversion factor',
          'metric', 'adjunction']:
    print(w.ljust(26), s.count(w))
