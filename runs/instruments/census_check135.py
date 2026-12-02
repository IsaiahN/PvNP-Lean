s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['functional completeness', 'sheffer stroke', 'nand', 'logical connective completeness',
          'measurement scale', 'stevens', 'ordinal scale', 'ratio scale',
          'assertion', 'exception handling', 'affirmative testing',
          'safety case', 'assurance case', 'breach clause', 'negative testing',
          'refusal clause', 'operator vocabulary']:
    print(w.ljust(32), s.count(w))
