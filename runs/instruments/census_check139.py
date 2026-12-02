s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['idealization', 'homo economicus', 'perfect rationality', 'absolute prohibition',
          'zero risk', 'unachievable requirement', 'perfect security', 'ideal observer',
          'impossible standard', 'unrealistic assumption', 'as if', 'ideal type']:
    print(w.ljust(28), s.count(w))
