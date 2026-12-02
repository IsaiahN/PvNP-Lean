s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
for w in ['statistical learning theory', 'vc dimension', 'empirical risk', 'risk bound',
          'occam', 'blumer', 'shoshani', 'cry pto', 'hardness of learning', 'learning with errors',
          'grue', 'problem of induction', 'hume', 'wolpert', 'sample complexity',
          'compressibility', 'kolmogorov complexity']:
    print(w.ljust(30), s.count(w))
