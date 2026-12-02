s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['transparency log', 'certificate transparency', 'public key infrastructure', 'notary',
          'timestamping', 'append-only', 'audit institution', 'inspector general', 'ombudsman',
          'pre-registration', 'adversarial collaboration', 'peer review', 'replication study',
          'reference material', 'certified reference', 'chain of custody', 'standards body']:
    print(w.ljust(28), s.count(w))
