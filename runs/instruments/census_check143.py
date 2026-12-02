s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['allocentric', 'egocentric', 'frame transform', 'pose', 'perspective taking',
          'reference frame', 'coordinate transform', 'viewpoint', 'observer',
          'cognitive map', 'spatial navigation', 'vantage point']:
    print(w.ljust(28), s.count(w))
