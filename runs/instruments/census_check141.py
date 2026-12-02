s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['patient reported outcome', 'patient reported', 'pro', 'biomarker',
          'human evaluation', 'human judgment anchor', 'automated metric',
          'reasonable person', 'subjective wellbeing', 'quality of life',
          'constitutive', 'anchor legitimate', 'xlum', 'human in the loop']:
    print(w.ljust(28), s.count(w))
