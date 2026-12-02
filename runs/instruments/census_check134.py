s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read().lower()
print('ledger rows approx:', s.count('result yielding'))
for w in ['sensor saturation', 'dynamic range', 'clipping', 'aliasing',
          'nyquist', 'sampling theorem', 'dropped transient', 'stale percept',
          'latency', 'out of date observation', 'failure detector', 'heartbeat',
          'telemetry loss', 'loss of contact', 'channel decay', 'sensor drift']:
    print(w.ljust(28), s.count(w))
