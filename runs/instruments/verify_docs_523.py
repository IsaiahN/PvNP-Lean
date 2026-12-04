"""RUN 524 verification (Docs-5): the new cards' presence, the hub's hrefs,
the em-dash sweep, and the repo-copy match. Mirrors verify_docs_497.py.
ALSO: the sync-hazard verification (the standing critical check) - the
workspace rung_npar.py must carry all five patches AND the OUTPATH fix
(the literal retired), and the repo copy must match byte-for-byte.
NO P vs NP claim anywhere: the checks below are structural only."""
from pathlib import Path
import re

ok = True

# the doc pages' structure (the converter is shared; all pages re-checked)
pages = ['bridge_s3d3_cut_topology.html', 'bridge_s3_pricing.html', 'bridge_br3cd_pricing.html',
         'corrected_chain.html', 'trackinvc_step.html', 'bridge_circuit_substrate.html',
         'bridge_br3_ac0_rung.html', 'record.html', 'index.html', 'truth_table.html']
for f in pages:
    s = Path(f).read_text(encoding='utf-8')
    checks = {
        'single html open': s.count('<html') == 1,
        'single html close': s.count('</html>') == 1,
        'no em/en dashes': ('\u2014' not in s) and ('\u2013' not in s),
        'stylesheet': 'assets/pvnp.css' in s,
    }
    if f != 'index.html':
        checks['single main'] = s.count('<main') == 1
        checks['statusbar footer'] = 'pvnp-statusbar' in s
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
    'Block5k - The Q1b Probe (reconciled)': 'Block5k.lean',
    'Block5m - The Budgeted Composition (the frontier\'s first lever)': 'Block5m.lean',
    'Block5n - The Two-Ledger Measure (the frontier\'s second lever)': 'Block5n.lean',
    'Block5o - The Internal-Not Polarity (the frontier\'s third lever)': 'Block5o.lean',
    'Block5r - The Levers\' Integration': 'Block5r.lean',
    'Block5p - The Reachability Predicate (S3-D3, session 1)': 'Block5p.lean',
    'Block5q2 - The Repaired Cut-F + The DAG Step (S3-D3, session 2)': 'Block5q2.lean',
    'Block5s - The Step-5 Skeleton': 'Block5s.lean',
    'Block5t - The Load-2 Lemma (SelDag Piece B)': 'Block5t.lean',
    'Block5u - The One-Clause Discharge (SelDag Piece C)': 'Block5u.lean',
    'The Corrected Intersection': 'intersection_correct.json',
    'The Batch-Split Ledger': 'rung_n16_results.jsonl.batched.jsonl',
    'The Growth-Law Audit': 'growth_law_reformulation.json',
    'The SelDag Breakdown': 'seldag_breakdown.json',
    'The SelDag Forall-Discharge Breakdown': 'seldag_all_breakdown.json',
    'The Cut/Topology Pricing': 'bridge_s3d3_cut_topology.html',
    'The S3 Pricing': 'bridge_s3_pricing.html',
}
for title, target in cards.items():
    present = title in hub and target in hub
    print('hub card:', title, '->', target, 'OK' if present else 'MISSING')
    ok = ok and present

# the counts are refreshed (the next run number after the record's last stamp)
count_ok = '524 stamped runs' in hub and 'Runs 106-524' in hub
print('hub counts refreshed to 524:', count_ok)
ok = ok and count_ok

# the record page carries the new stamp
rec = Path('record.html').read_text(encoding='utf-8', errors='replace')
print('record.html carries RUN 524:', 'RUN 524' in rec)
ok = ok and ('RUN 524' in rec)

# no em/en dashes in the hub or the new data banks; the record md's check is
# scoped to the recent tail (the historical record carries pre-existing dashes
# in its early sections; the converter strips them at render - record.html OK)
for f in ['index.html', 'record/data/intersection_correct.json', 'record/data/dnf_intersection.json',
          'record/data/dag_supply.json', 'record/data/seldag_breakdown.json',
          'record/data/seldag_all_breakdown.json', 'record/data/growth_law_reformulation.json',
          'record/data/rung_n16_results.jsonl.batched.jsonl']:
    s = Path(f).read_text(encoding='utf-8', errors='replace')
    dashes = ('\u2014' in s) or ('\u2013' in s)
    print(f, 'no em/en dashes:', not dashes)
    ok = ok and not dashes
tail = Path('TETHER_VPVNP_TRANSFER_RECORD.md').read_text(encoding='utf-8', errors='replace')[-12000:]
tail_dashes = ('\u2014' in tail) or ('\u2013' in tail)
print('record md recent tail (the last 12000 chars) no em/en dashes:', not tail_dashes)
ok = ok and not tail_dashes

# THE SYNC-HAZARD VERIFICATION (the standing critical check): the workspace
# master's five patches present, THE OUTPATH LITERAL RETIRED (the run-498
# fix re-applied at Docs-5 after it was found gone), and the repo copy
# byte-identical to it
master = Path('rung_npar.py').read_text(encoding='utf-8', errors='replace')
repo_npar = Path('PvNP-Lean/runs/instruments/rung_npar.py')
repo = repo_npar.read_text(encoding='utf-8', errors='replace') if repo_npar.exists() else ''
patches = ['import gc', 'RUN-469 MEMORY PATCH', 'RUN-486 VISIBILITY PATCH', 'GREEDY-FIRST', 'cover-cause']
for marker in patches:
    a, b = marker in master, marker in repo
    print('rung_npar.py patch marker:', marker, 'master', 'OK' if a else 'WIPED', '/ repo', 'OK' if b else 'WIPED')
    ok = ok and a and b
lit_m, lit_r = "'OUTPATH'" in master, "'OUTPATH'" in repo
print('OUTPATH literal retired: master', 'OK' if not lit_m else 'LIVE', '/ repo', 'OK' if not lit_r else 'LIVE')
ok = ok and (not lit_m) and (not lit_r)
match = repo_npar.exists() and Path('rung_npar.py').read_bytes() == repo_npar.read_bytes()
print('rung_npar.py repo copy matches the patched master:', 'OK' if match else 'MISMATCH/MISSING')
ok = ok and match

# the repo copies match (post-publish the site pages + data land in PvNP-Lean)
repo_checks = [
    ('PvNP-Lean/docs/index.html', 'index.html'),
    ('PvNP-Lean/docs/record.html', 'record.html'),
    ('PvNP-Lean/docs/truth_table.html', 'truth_table.html'),
    ('PvNP-Lean/docs/bridge_s3d3_cut_topology.html', 'bridge_s3d3_cut_topology.html'),
    ('PvNP-Lean/docs/bridge_s3_pricing.html', 'bridge_s3_pricing.html'),
    ('PvNP-Lean/record/data/intersection_correct.json', 'record/data/intersection_correct.json'),
    ('PvNP-Lean/record/data/dnf_intersection.json', 'record/data/dnf_intersection.json'),
    ('PvNP-Lean/record/data/dag_supply.json', 'record/data/dag_supply.json'),
    ('PvNP-Lean/record/data/seldag_breakdown.json', 'record/data/seldag_breakdown.json'),
    ('PvNP-Lean/record/data/seldag_all_breakdown.json', 'record/data/seldag_all_breakdown.json'),
    ('PvNP-Lean/record/data/growth_law_reformulation.json', 'record/data/growth_law_reformulation.json'),
    ('PvNP-Lean/record/data/rung_n16_results.jsonl.batched.jsonl', 'record/data/rung_n16_results.jsonl.batched.jsonl'),
    ('PvNP-Lean/record/data/dag_sweep_results.json', 'record/data/dag_sweep_results.json'),
    ('PvNP-Lean/record/data/s2_placement.json', 'record/data/s2_placement.json'),
    ('PvNP-Lean/record/data/lpq_nonvacuity.json', 'record/data/lpq_nonvacuity.json'),
    ('PvNP-Lean/record/data/antimult_check.json', 'record/data/antimult_check.json'),
    ('PvNP-Lean/record/TETHER_VPVNP_TRANSFER_RECORD.md', 'TETHER_VPVNP_TRANSFER_RECORD.md'),
    ('PvNP-Lean/lean/LeanReceipts/Block5k.lean', 'LeanReceipts/LeanReceipts/Block5k.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5m.lean', 'LeanReceipts/LeanReceipts/Block5m.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5n.lean', 'LeanReceipts/LeanReceipts/Block5n.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5o.lean', 'LeanReceipts/LeanReceipts/Block5o.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5r.lean', 'LeanReceipts/LeanReceipts/Block5r.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5p.lean', 'LeanReceipts/LeanReceipts/Block5p.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5q2.lean', 'LeanReceipts/LeanReceipts/Block5q2.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5q.lean', 'LeanReceipts/LeanReceipts/Block5q.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5s.lean', 'LeanReceipts/LeanReceipts/Block5s.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5t.lean', 'LeanReceipts/LeanReceipts/Block5t.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5u.lean', 'LeanReceipts/LeanReceipts/Block5u.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block2.lean', 'LeanReceipts/LeanReceipts/Block2.lean'),
    ('PvNP-Lean/runs/instruments/antimult_check.py', 'antimult_check.py'),
    ('PvNP-Lean/runs/instruments/pairing_graph.py', 'pairing_graph.py'),
    ('PvNP-Lean/runs/instruments/rung_npar.py', 'rung_npar.py'),
]
for dst, src in repo_checks:
    a, b = Path(dst), Path(src)
    match = a.exists() and b.exists() and a.read_bytes() == b.read_bytes()
    print('repo copy:', dst, 'OK' if match else 'MISMATCH/MISSING')
    ok = ok and match

# the repo-side instruments with no workspace master (the repo copy is the
# surviving one): presence only
for f in ['dag_supply.py', 'dnf_intersection.py', 'batch_split.py', 's2_pairwise.py',
          'lpq_nonvacuity.py', 'intersection_check.py', 'n16_pairwise.py', 'dag_sweep.py',
          'dag_census_ext.py']:
    p = Path('PvNP-Lean/runs/instruments') / f
    print('repo instrument (repo-only):', f, 'present' if p.exists() else 'MISSING')
    ok = ok and p.exists()

# the in-flight lanes: expected NOT landed (their absence is the expected state)
print('Block5v.lean in flight (expected absent):',
      'OK' if not Path('LeanReceipts/LeanReceipts/Block5v.lean').exists() else 'LANDED (re-check the hub)')
print('seldag_all_breakdown.json landed:', 'OK' if Path('record/data/seldag_all_breakdown.json').exists() else 'MISSING')

# the stamp note in the repo README carries the Docs-5 refresh
readme = Path('PvNP-Lean/README.md').read_text(encoding='utf-8')
stamp_ok = 'Docs-5 refresh banked' in readme and 'Block5t/u' in readme and 'OUTPATH' in readme
print('README stamp note refreshed:', stamp_ok)
ok = ok and stamp_ok

print('ALL OK' if ok else 'PROBLEMS FOUND')
