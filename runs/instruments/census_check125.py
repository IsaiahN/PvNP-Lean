s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['locality sensitive hashing', 'nearest neighbor', 'similarity search', 'metric embedding',
          'subgraph isomorphism', 'graph matching', 'graph edit distance',
          'structure mapping', 'analogical reasoning', 'analogy',
          'information retrieval', 'query document', 'ranking', 'collaborative filtering',
          'pattern matching', 'string matching', 'automata matching']:
    print(w.ljust(28), s.count(w))
