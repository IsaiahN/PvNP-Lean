s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['multi messenger', 'gravitational wave counterpart', 'triangulation',
          'independent replication', 'reproducibility project', 'many labs',
          'inter laboratory', 'key comparison', 'reference material', 'metrology',
          'cross validation', 'holdout', 'out of sample', 'data leakage',
          'common mode error', 'shared calibration']:
    print(w.ljust(30), s.count(w))
