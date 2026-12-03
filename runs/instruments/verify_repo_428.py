"""RUN 428 verification of the PUBLISHED repo copies (PvNP-Lean/docs)."""
from pathlib import Path

docs = Path('PvNP-Lean/docs')
ok = True
for f in ['corrected_chain.html', 'trackinvc_step.html',
          'bridge_circuit_substrate.html', 'bridge_br3_ac0_rung.html']:
    p = docs / f
    s = p.read_text(encoding='utf-8')
    checks = {
        'exists': p.exists(),
        'h1': '<h1>' in s,
        'no em/en dashes': ('\u2014' not in s) and ('\u2013' not in s),
        'single html close': s.count('</html>') == 1,
    }
    bad = [k for k, v in checks.items() if not v]
    print(f, 'OK' if not bad else 'FAIL: ' + ', '.join(bad))
    ok = ok and not bad

hub = (docs / 'index.html').read_text(encoding='utf-8')
cards = hub.count('class="card"')
print('hub cards:', cards,
      '| corrected_chain card:', 'corrected_chain.html' in hub,
      '| 4 paper-form cards:', all(x in hub for x in
          ['trackinvc_step.html', 'bridge_circuit_substrate.html', 'bridge_br3_ac0_rung.html']),
      '| 6 Lean block cards:', all(x in hub for x in
          ['Block5c.lean', 'Block5d.lean', 'Block5e.lean', 'Bridge.lean', 'BridgeAc0.lean', 'ReceiptA3.lean']))
ok = ok and cards >= 20

data = Path('PvNP-Lean/record/data/corrected_chain_paper_form.md')
s = data.read_text(encoding='utf-8')
print('paper-form synced:', data.exists(), '| lines:', len(s.splitlines()),
      '| no em/en dashes:', ('\u2014' not in s) and ('\u2013' not in s))
ok = ok and ('\u2014' not in s) and ('\u2013' not in s)

lean = Path('PvNP-Lean/lean/LeanReceipts')
blocks = ['Block5c.lean', 'Block5d.lean', 'Block5e.lean', 'Bridge.lean', 'BridgeAc0.lean', 'ReceiptA3.lean']
print('lean blocks synced:', all((lean / b).exists() for b in blocks))
ok = ok and all((lean / b).exists() for b in blocks)

print('ALL OK' if ok else 'PROBLEMS FOUND')
