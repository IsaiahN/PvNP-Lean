s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['intention to treat', 'intention to treat', 'falsification test', 'negative control',
          'placebo test', 'pre test trend', 'specification curve', 'p hacking',
          'researcher degrees of freedom', 'garden of forking paths', 'outcome switching',
          'harking', 'hypothesizing after results', 'publication bias', 'file drawer',
          'adversarial collaboration', 'red team']:
    print(w.ljust(32), s.count(w))
