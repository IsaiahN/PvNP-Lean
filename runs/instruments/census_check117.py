s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['abstract interpretation', 'galois connection', 'round trip', 'padding argument',
          'padding lemma', 'strict link', 'hierarchy collapse', 'EXP equals NEXP',
          'time hierarchy', 'space hierarchy', 'stratified', 'layered architecture',
          'encapsulation', 'refinement', 'abstraction concretization']:
    print(w.ljust(30), s.count(w))
