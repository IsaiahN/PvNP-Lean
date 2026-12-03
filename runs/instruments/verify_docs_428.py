"""RUN 428 verification: the four new doc pages' structure + the em-dash sweep."""
from pathlib import Path

ok = True
for f in ['corrected_chain.html', 'trackinvc_step.html',
          'bridge_circuit_substrate.html', 'bridge_br3_ac0_rung.html']:
    s = Path(f).read_text(encoding='utf-8')
    checks = {
        'single html open': s.count('<html') == 1,
        'single html close': s.count('</html>') == 1,
        'single main': s.count('<main') == 1,
        'single sidebar': s.count('pvnp-sidebar') == Path('record.html').read_text(encoding='utf-8').count('pvnp-sidebar'),
        'no unescaped ampersand-intro': '<em>' not in s,
        'no em/en dashes': ('\u2014' not in s) and ('\u2013' not in s),
        'stylesheet': 'assets/pvnp.css' in s,
        'statusbar footer': 'pvnp-statusbar' in s,
    }
    bad = [k for k, v in checks.items() if not v]
    print(f, 'OK' if not bad else 'FAIL: ' + ', '.join(bad))
    ok = ok and not bad

# the hub's new cards resolve: every local href on index.html exists
hub = Path('index.html').read_text(encoding='utf-8')
import re
missing = []
for href in set(re.findall(r'href="([^"#]+\.html)"', hub)):
    if not href.startswith('http') and not Path(href).exists():
        missing.append(href)
print('hub local hrefs all exist:', not missing, missing or '')

# no em/en dashes in the hub or the new paper-form
for f in ['index.html', 'record/data/corrected_chain_paper_form.md']:
    s = Path(f).read_text(encoding='utf-8')
    dashes = ('\u2014' in s) or ('\u2013' in s)
    print(f, 'no em/en dashes:', not dashes)
    ok = ok and not dashes
print('ALL OK' if ok else 'PROBLEMS FOUND')
