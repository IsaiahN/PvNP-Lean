s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['fixed point tower', 'iterated closure', 'successor ordinal', 'tower of classes',
          'lower bound from upper', 'diagonal up', 'fixed point', 'predecessor',
          'bounded arithmetic reflection', 'tower of theories', 'consistency strength']:
    print(w.ljust(28), s.count(w))
