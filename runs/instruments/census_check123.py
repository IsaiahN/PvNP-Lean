s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['framing effect', 'question wording', 'specification gaming', 'reward hacking',
          'objective misspecification', 'pre registration', 'research programme',
          'paradigm', 'axiom selection', 'red team', 'adversarial question',
          'direction of the question', 'problem formulation', 'question framing',
          'off distribution', 'distributional shift', 'goodhart']:
    print(w.ljust(28), s.count(w))
