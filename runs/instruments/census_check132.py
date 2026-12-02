s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['affordance', 'situated cognition', 'extended mind', 'distributed cognition',
          'ecological rationality', 'bounded rationality', 'fast and frugal',
          'morphological computation', 'embodiment', 'robot ecology',
          'microbiome transplant', 'invasion biology', 'introduced species',
          'habitat enumeration', 'agent habitat', 'lift move', 'cayley']:
    print(w.ljust(30), s.count(w))
