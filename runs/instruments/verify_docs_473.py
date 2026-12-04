"""RUN 473 verification (Docs-3): the new page's structure, the hub's cards and
hrefs, the em-dash sweep, and the repo-copy match. Mirrors verify_docs_456.py."""
from pathlib import Path
import re

ok = True

# the new doc page (plus the earlier refresh pages re-checked: the converter is shared)
for f in ['bridge_s3_pricing.html', 'bridge_br3cd_pricing.html', 'corrected_chain.html',
          'trackinvc_step.html', 'bridge_circuit_substrate.html', 'bridge_br3_ac0_rung.html']:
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
    'The S3 Pricing': 'bridge_s3_pricing.html',
    'Block5g - The Depth-4 Mirror (S3-D1)': 'Block5g.lean',
    'The Class Proof - Three Windows': 'record.html',
    'ReceiptTau12 - The n=12 Window': 'ReceiptTau12.lean',
    'ReceiptTau10 - The n=10 Window': 'ReceiptTau10.lean',
    'Block2 Section 9 - The Flatness Theorem': 'Block2.lean',
    'The Instrument and Data Banks': 'record/data',
}
for title, target in cards.items():
    present = title in hub and target in hub
    print('hub card:', title, '->', target, 'OK' if present else 'MISSING')
    ok = ok and present

# the counts are refreshed (the next run number after the record's last stamp)
count_ok = '473 stamped runs' in hub and 'Runs 106-473' in hub
print('hub counts refreshed to 473:', count_ok)
ok = ok and count_ok

# the three window receipts' edges are on the hub
for edge in ['tau(14) &gt;= 33', 'tau(12) &gt;= 10', 'tau(10) &gt;= 13']:
    present = edge in hub
    print('hub window receipt:', edge, 'OK' if present else 'MISSING')
    ok = ok and present

# no em/en dashes in the hub, the new paper-form, or the data banks
for f in ['index.html', 'record/data/bridge_s3_pricing_paper_form.md',
          'record/data/s2_sweep_results.json', 'record/data/s2_placement.json',
          'record/data/weak_dual_pairs_n10.json', 'record/data/weak_dual_pairs_n12.json',
          'record/data/antimult_check.json', 'record/data/tau_lit_census_rerun.json']:
    s = Path(f).read_text(encoding='utf-8', errors='replace')
    dashes = ('\u2014' in s) or ('\u2013' in s)
    print(f, 'no em/en dashes:', not dashes)
    ok = ok and not dashes

# the repo copies match (post-publish the site pages + data land in PvNP-Lean)
repo_checks = [
    ('PvNP-Lean/docs/bridge_s3_pricing.html', 'bridge_s3_pricing.html'),
    ('PvNP-Lean/docs/index.html', 'index.html'),
    ('PvNP-Lean/docs/record.html', 'record.html'),
    ('PvNP-Lean/record/data/bridge_s3_pricing_paper_form.md', 'record/data/bridge_s3_pricing_paper_form.md'),
    ('PvNP-Lean/record/data/s2_sweep_results.json', 'record/data/s2_sweep_results.json'),
    ('PvNP-Lean/record/data/s2_placement.json', 'record/data/s2_placement.json'),
    ('PvNP-Lean/record/data/weak_dual_pairs_n10.json', 'record/data/weak_dual_pairs_n10.json'),
    ('PvNP-Lean/record/data/weak_dual_pairs_n12.json', 'record/data/weak_dual_pairs_n12.json'),
    ('PvNP-Lean/record/data/antimult_check.json', 'record/data/antimult_check.json'),
    ('PvNP-Lean/record/data/tau_lit_census_rerun.json', 'record/data/tau_lit_census_rerun.json'),
    ('PvNP-Lean/record/TETHER_VPVNP_TRANSFER_RECORD.md', 'TETHER_VPVNP_TRANSFER_RECORD.md'),
    ('PvNP-Lean/lean/LeanReceipts/Block5g.lean', 'LeanReceipts/LeanReceipts/Block5g.lean'),
    ('PvNP-Lean/lean/LeanReceipts/WeakDualExt.lean', 'LeanReceipts/LeanReceipts/WeakDualExt.lean'),
    ('PvNP-Lean/lean/LeanReceipts/ReceiptTau12.lean', 'LeanReceipts/LeanReceipts/ReceiptTau12.lean'),
    ('PvNP-Lean/lean/LeanReceipts/ReceiptTau10.lean', 'LeanReceipts/LeanReceipts/ReceiptTau10.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block2.lean', 'LeanReceipts/LeanReceipts/Block2.lean'),
    ('PvNP-Lean/runs/instruments/s2_sweep.py', 'PvNP-Lean/runs/instruments/s2_sweep.py'),
    ('PvNP-Lean/runs/instruments/s2_placement.py', 'PvNP-Lean/runs/instruments/s2_placement.py'),
    ('PvNP-Lean/runs/instruments/antimult_check.py', 'antimult_check.py'),
    ('PvNP-Lean/runs/instruments/pairing_graph.py', 'pairing_graph.py'),
    ('PvNP-Lean/runs/instruments/weak_dual_receipts_gen.py', 'weak_dual_receipts_gen.py'),
    ('PvNP-Lean/runs/instruments/d16_analyzer.py', 'd16_analyzer.py'),
]
for dst, src in repo_checks:
    a, b = Path(dst), Path(src)
    if dst == src:
        match = a.exists()
        verdict = 'present (master removed, repo copy is the surviving one)' if match else 'MISSING'
    else:
        match = a.exists() and b.exists() and a.read_bytes() == b.read_bytes()
        verdict = 'OK' if match else 'MISMATCH/MISSING'
    print('repo copy:', dst, verdict)
    ok = ok and match

# the stamp note in the repo README carries the Docs-3 refresh
readme = Path('PvNP-Lean/README.md').read_text(encoding='utf-8')
stamp_ok = 'Docs-3 refresh banked' in readme and 'Block5g' in readme
print('README stamp note refreshed:', stamp_ok)
ok = ok and stamp_ok

print('ALL OK' if ok else 'PROBLEMS FOUND')
