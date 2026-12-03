"""RUN 456 verification: the docs refresh - the new page's structure, the hub's
cards and hrefs, the em-dash sweep, and the repo-copy match."""
from pathlib import Path
import re

ok = True

# the new doc page (plus the 428 pages re-checked: the converter is shared)
for f in ['bridge_br3cd_pricing.html', 'corrected_chain.html', 'trackinvc_step.html',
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

# the hub's local hrefs all exist
hub = Path('index.html').read_text(encoding='utf-8')
missing = []
for href in set(re.findall(r'href="([^"#]+\.html)"', hub)):
    if not href.startswith('http') and not Path(href).exists():
        missing.append(href)
print('hub local hrefs all exist:', not missing, missing or '')
ok = ok and not missing

# the new cards are present and point where they claim
cards = {
    'BridgeUnrestricted - BR3-c-alpha': 'BridgeUnrestricted.lean',
    'WeakDual - The Counting Lemma': 'WeakDual.lean',
    'ReceiptTau14 - The First Pipeline Instance': 'ReceiptTau14.lean',
    'The BR3-c/d Pricing': 'bridge_br3cd_pricing.html',
    'The Instrument and Data Banks': 'record/data',
}
for title, target in cards.items():
    present = title in hub and target in hub
    print('hub card:', title, '->', target, 'OK' if present else 'MISSING')
    ok = ok and present

# the ReceiptA3 card verified current (the hub already carried it)
a3 = 'ReceiptA3 - The A3set Wall Datum' in hub and 'ReceiptA3.lean' in hub
print('hub card ReceiptA3 verified current:', a3)
ok = ok and a3

# no em/en dashes in the hub, the new paper-form, or the new data banks
for f in ['index.html', 'record/data/bridge_br3cd_pricing_paper_form.md',
          'record/data/d_checker_results.json', 'record/data/d16_analyzer_results.json',
          'record/data/antimult_check.json', 'record/data/weak_dual_pairs_n14.json',
          'record/data/tau_lit_census_rerun.json', 'record/data/pairing_graph_n12s10.json']:
    s = Path(f).read_text(encoding='utf-8', errors='replace')
    dashes = ('\u2014' in s) or ('\u2013' in s)
    print(f, 'no em/en dashes:', not dashes)
    ok = ok and not dashes

# the repo copies match (post-build_repo the site pages + data land in PvNP-Lean)
repo_checks = [
    ('PvNP-Lean/docs/bridge_br3cd_pricing.html', 'bridge_br3cd_pricing.html'),
    ('PvNP-Lean/docs/index.html', 'index.html'),
    ('PvNP-Lean/record/data/bridge_br3cd_pricing_paper_form.md', 'record/data/bridge_br3cd_pricing_paper_form.md'),
    ('PvNP-Lean/record/data/d_checker_results.json', 'record/data/d_checker_results.json'),
    ('PvNP-Lean/record/data/d16_analyzer_results.json', 'record/data/d16_analyzer_results.json'),
    ('PvNP-Lean/record/data/antimult_check.json', 'record/data/antimult_check.json'),
    ('PvNP-Lean/record/data/weak_dual_pairs_n14.json', 'record/data/weak_dual_pairs_n14.json'),
    ('PvNP-Lean/record/data/tau_lit_census_rerun.json', 'record/data/tau_lit_census_rerun.json'),
    ('PvNP-Lean/record/data/pairing_graph_n12s10.json', 'record/data/pairing_graph_n12s10.json'),
    ('PvNP-Lean/lean/LeanReceipts/BridgeUnrestricted.lean', 'LeanReceipts/LeanReceipts/BridgeUnrestricted.lean'),
    ('PvNP-Lean/lean/LeanReceipts/WeakDual.lean', 'LeanReceipts/LeanReceipts/WeakDual.lean'),
    ('PvNP-Lean/lean/LeanReceipts/ReceiptTau14.lean', 'LeanReceipts/LeanReceipts/ReceiptTau14.lean'),
    ('PvNP-Lean/lean/LeanReceipts/ReceiptA3.lean', 'LeanReceipts/LeanReceipts/ReceiptA3.lean'),
    ('PvNP-Lean/runs/instruments/d_checker.py', 'd_checker.py'),
    ('PvNP-Lean/runs/instruments/d16_analyzer.py', 'd16_analyzer.py'),
    ('PvNP-Lean/runs/instruments/antimult_check.py', 'antimult_check.py'),
    ('PvNP-Lean/runs/instruments/weak_dual_pairs.py', 'weak_dual_pairs.py'),
    ('PvNP-Lean/lean/scripts/gen_tau14.py', 'LeanReceipts/scripts/gen_tau14.py'),
]
for dst, src in repo_checks:
    a, b = Path(dst), Path(src)
    match = a.exists() and b.exists() and a.read_bytes() == b.read_bytes()
    print('repo copy match:', dst, 'OK' if match else 'MISMATCH/MISSING')
    ok = ok and match

# the stamp note in the repo README carries the refresh
readme = Path('PvNP-Lean/README.md').read_text(encoding='utf-8')
stamp_ok = 'the docs refresh banked' in readme and 'ReceiptTau14' in readme
print('README stamp note refreshed:', stamp_ok)
ok = ok and stamp_ok

print('ALL OK' if ok else 'PROBLEMS FOUND')
