s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['quantum', 'steganograph', 'covert channel', 'biometric', 'vulnerab', 'exploit',
          'hash function', 'lattice', 'post-quantum', 'watermark', 'forensic accounting',
          'cheminformatics', 'side-channel', 'key management', 'random number generator']:
    print(w.ljust(24), s.count(w))
