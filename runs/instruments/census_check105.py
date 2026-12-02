s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['probabilistically checkable', 'pcp theorem', 'multi-prover', 'witness hiding',
          'zero knowledge', 'random oracle', 'fiat-shamir', 'merkle', 'oblivious transfer',
          'attestation', 'root of trust', 'trusted execution', 'deniable proof',
          'non-interactive zero', 'public coin', 'arthur-merlin']:
    print(w.ljust(26), s.count(w))
