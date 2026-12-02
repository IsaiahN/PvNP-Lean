s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['root cause analysis', 'five whys', 'fault tree', 'bottleneck',
          'theory of constraints', 'data centric ai', 'data centric', 'pipeline debugging',
          'upstream fix', 'downstream symptom', 'leading indicator', 'lagging indicator',
          'measurement gap', 'unmeasured link', 'local optimization']:
    print(w.ljust(28), s.count(w))
