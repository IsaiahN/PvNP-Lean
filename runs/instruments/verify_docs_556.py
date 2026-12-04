"""RUN 558 verification (Docs-6): the new cards' presence, the hub's hrefs,
the em-dash sweep, and the repo-copy match. Mirrors verify_docs_523.py.
ALSO: the sync-hazard verification (the standing critical check) - the
workspace rung_npar.py must carry BOTH OOM guards (the RUN-529 defs + the
integer_cover body's guarded _build_covers_with_retry call + packing_lp's
own guarded build) plus the earlier patches AND the OUTPATH fix, and the
repo copy must match byte-for-byte.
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
    'Block5v - The Function Identity (G1)': 'Block5v.lean',
    'Block5w - The S0 Route B\'s Discharge (the Six Viable Windows)': 'Block5w.lean',
    'Block5x - The Frontier\'s Receipts\' Consumption': 'Block5x.lean',
    'Block5y - The Forced-Leaf Structure Theorem (G2)': 'Block5y.lean',
    'The Extended DAG Census': 'dag_census_ext.json',
    'The G2 Leaf Pin': 'g2_leaf_pin.json',
    'The Coupling-Relaxed Verdict': 'coupling_relaxed_verdict.json',
    'The NAT-Premise Verdict': 'nat_premise_rungs.json',
    'The Reduced N16-Pairwise': 'n16_pairwise_areduced.json',
}
for title, target in cards.items():
    present = title in hub and target in hub
    print('hub card:', title, '->', target, 'OK' if present else 'MISSING')
    ok = ok and present

# the in-flight lanes are NOT carded (their absence on the hub is the expected state)
for title in ['Block5q - ', 'Block5z', 'Block5aa']:
    carded = title in hub and 'LeanReceipts/%s.lean' % title.split(' - ')[0] in hub
    print('in-flight lane not carded:', title.strip(), 'OK' if not carded else 'CARDED (unexpected)')
    ok = ok and not carded

# the counts are refreshed (the next run number after the record's last stamp)
count_ok = '558 stamped runs' in hub and 'Runs 106-558' in hub
print('hub counts refreshed to 558:', count_ok)
ok = ok and count_ok

# the record page carries the new stamp
rec = Path('record.html').read_text(encoding='utf-8', errors='replace')
print('record.html carries RUN 558:', 'RUN 558' in rec)
ok = ok and ('RUN 558' in rec)

# no em/en dashes in the hub or the new data banks; the record md's check is
# scoped to the recent tail (the historical record carries pre-existing dashes
# in its early sections; the converter strips them at render - record.html OK)
for f in ['index.html', 'record/data/g2_leaf_pin.json', 'record/data/g2_leaf_pin_windows.json',
          'record/data/coupling_relaxed_verdict.json', 'record/data/coupling_relaxed_verdict.md',
          'record/data/nat_premise_rungs.json', 'record/data/n16_pairwise_areduced.json',
          'record/data/dag_census_ext.json', 'record/data/seldag_all_breakdown.json']:
    s = Path(f).read_text(encoding='utf-8', errors='replace')
    dashes = ('\u2014' in s) or ('\u2013' in s)
    print(f, 'no em/en dashes:', not dashes)
    ok = ok and not dashes
tail = Path('TETHER_VPVNP_TRANSFER_RECORD.md').read_text(encoding='utf-8', errors='replace')[-12000:]
tail_dashes = ('\u2014' in tail) or ('\u2013' in tail)
print('record md recent tail (the last 12000 chars) no em/en dashes:', not tail_dashes)
ok = ok and not tail_dashes

# the coupling bank still parses after the dash scrub
import json
try:
    json.loads(Path('record/data/coupling_relaxed_verdict.json').read_text(encoding='utf-8'))
    print('coupling_relaxed_verdict.json parses after the scrub: OK')
except Exception as e:
    print('coupling_relaxed_verdict.json BROKEN after the scrub:', e)
    ok = False

# THE SYNC-HAZARD VERIFICATION (the standing critical check): the workspace
# master's five patches present, BOTH OOM GUARDS present (the RUN-529 defs +
# the integer_cover body's guarded _build_covers_with_retry call + packing_lp's
# own guarded build), THE OUTPATH LITERAL RETIRED, and the repo copy
# byte-identical to it
master = Path('rung_npar.py').read_text(encoding='utf-8', errors='replace')
repo_npar = Path('PvNP-Lean/runs/instruments/rung_npar.py')
repo = repo_npar.read_text(encoding='utf-8', errors='replace') if repo_npar.exists() else ''
patches = ['import gc', 'RUN-469 MEMORY PATCH', 'RUN-486 VISIBILITY PATCH', 'GREEDY-FIRST', 'cover-cause']
oom_guards = [
    ('the RUN-529 guard block', 'RUN-529'),
    ('the guarded builder def', 'def _build_covers_with_retry'),
    ('the integer_cover body\'s guarded call', "_build_covers_with_retry(on_pts, adm)   # THE RUN-529 GUARD"),
    ("packing_lp's own guarded build", "packing_lp's own build is guarded too"),
]
for marker in patches:
    a, b = marker in master, marker in repo
    print('rung_npar.py patch marker:', marker, 'master', 'OK' if a else 'WIPED', '/ repo', 'OK' if b else 'WIPED')
    ok = ok and a and b
for name, marker in oom_guards:
    a, b = marker in master, marker in repo
    print('rung_npar.py OOM guard:', name, 'master', 'OK' if a else 'MISSING', '/ repo', 'OK' if b else 'MISSING')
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
    ('PvNP-Lean/record/data/g2_leaf_pin.json', 'record/data/g2_leaf_pin.json'),
    ('PvNP-Lean/record/data/g2_leaf_pin_windows.json', 'record/data/g2_leaf_pin_windows.json'),
    ('PvNP-Lean/record/data/coupling_relaxed_verdict.json', 'record/data/coupling_relaxed_verdict.json'),
    ('PvNP-Lean/record/data/coupling_relaxed_verdict.md', 'record/data/coupling_relaxed_verdict.md'),
    ('PvNP-Lean/record/data/nat_premise_rungs.json', 'record/data/nat_premise_rungs.json'),
    ('PvNP-Lean/record/data/n16_pairwise_areduced.json', 'record/data/n16_pairwise_areduced.json'),
    ('PvNP-Lean/record/data/dag_census_ext.json', 'record/data/dag_census_ext.json'),
    ('PvNP-Lean/record/data/seldag_all_breakdown.json', 'record/data/seldag_all_breakdown.json'),
    ('PvNP-Lean/record/data/dag_sweep_results.json', 'record/data/dag_sweep_results.json'),
    ('PvNP-Lean/record/data/s2_placement.json', 'record/data/s2_placement.json'),
    ('PvNP-Lean/record/data/lpq_nonvacuity.json', 'record/data/lpq_nonvacuity.json'),
    ('PvNP-Lean/record/data/antimult_check.json', 'record/data/antimult_check.json'),
    ('PvNP-Lean/record/TETHER_VPVNP_TRANSFER_RECORD.md', 'TETHER_VPVNP_TRANSFER_RECORD.md'),
    ('PvNP-Lean/lean/LeanReceipts/Block5v.lean', 'LeanReceipts/LeanReceipts/Block5v.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5w.lean', 'LeanReceipts/LeanReceipts/Block5w.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5x.lean', 'LeanReceipts/LeanReceipts/Block5x.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5y.lean', 'LeanReceipts/LeanReceipts/Block5y.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5u.lean', 'LeanReceipts/LeanReceipts/Block5u.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block2.lean', 'LeanReceipts/LeanReceipts/Block2.lean'),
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
          'dag_census_ext.py', 'g2_leaf_pin_rerun.py', 'finalize_g2_leaf_pin.py',
          'nat_premise_rungs.py', 'n16_pairwise_areduced.py']:
    p = Path('PvNP-Lean/runs/instruments') / f
    print('repo instrument (repo-only):', f, 'present' if p.exists() else 'MISSING')
    ok = ok and p.exists()

# the in-flight lanes: file present on disk per the early-write discipline,
# but NO landing stamp yet (the record's last is RUN 558) - uncarded is correct;
# their hub cards are checked absent above
for lane in ['Block5z', 'Block5aa']:
    on_disk = Path('LeanReceipts/LeanReceipts/%s.lean' % lane).exists()
    stamped = ('SUBAGENT %s LANDED' % lane) in Path('TETHER_VPVNP_TRANSFER_RECORD.md').read_text(encoding='utf-8', errors='replace')
    print('%s: file on disk %s, landing stamp %s - uncarded per the discipline' % (
        lane, 'present' if on_disk else 'absent', 'present (RE-CHECK)' if stamped else 'absent (expected)'))
    ok = ok and not stamped
print('Block5q.lean in flight (present, uncarded per the discipline):',
      'OK' if Path('LeanReceipts/LeanReceipts/Block5q.lean').exists() else 'MISSING')

# the stamp note in the repo README carries the Docs-6 refresh
readme = Path('PvNP-Lean/README.md').read_text(encoding='utf-8')
stamp_ok = 'Docs-6 refresh banked' in readme and '558' in readme and 'OUTPATH' in readme
print('README stamp note refreshed:', stamp_ok)
ok = ok and stamp_ok

print('ALL OK' if ok else 'PROBLEMS FOUND')
