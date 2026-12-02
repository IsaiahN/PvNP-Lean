s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['prediction market', 'voting', 'majority vote', 'wisdom of crowd', 'crowdsourcing',
          'delphi', 'consensus', 'aggregation', 'ensemble', 'reputation system',
          'market maker', 'judgment aggregation', 'social choice']:
    print(w.ljust(26), s.count(w))
