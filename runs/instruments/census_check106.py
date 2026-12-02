s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['unclonable', 'no-cloning', 'physical unclonable', 'quantum money', 'device-independent',
          'self-testing', 'quantum random', 'copy-protection', 'one-time pad', 'information-theoretic secrecy',
          'oblivious transfer', 'secret sharing', 'zero-knowledge proof']:
    print(w.ljust(28), s.count(w))
