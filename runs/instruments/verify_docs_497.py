"""RUN 495 verification (Docs-4): the new page's structure, the hub's cards and
hrefs, the em-dash sweep, and the repo-copy match. Mirrors verify_docs_473.py.
ALSO: the sync-hazard verification (the run-486 incident's fix) - the workspace
rung_npar.py must carry all five patches AND the repo copy must match byte-for-byte."""
from pathlib import Path
import re

ok = True

# the new doc page (plus the earlier refresh pages re-checked: the converter is shared)
for f in ['bridge_s3d3_cut_topology.html', 'bridge_s3_pricing.html', 'bridge_br3cd_pricing.html',
          'corrected_chain.html', 'trackinvc_step.html', 'bridge_circuit_substrate.html',
          'bridge_br3_ac0_rung.html']:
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
    'The Cut/Topology Pricing': 'bridge_s3d3_cut_topology.html',
    'Block5h - The Sharing Test (S3-D2)': 'Block5h.lean',
    'Block5i - The S2 Discharge Trajectory (S2REFORM)': 'Block5i.lean',
    'Block5j - The Constructive Selection': 'Block5j.lean',
    'Block5l - The Misclassification Data-Supply (Q1b)': 'Block5l.lean',
    'Block2 Section 10 - The LP-Duality Layer (K6)': 'Block2.lean',
    'Block2 Section 9 - The Flatness Theorem': 'Block2.lean',
    'The S3 Pricing': 'bridge_s3_pricing.html',
    'The Instrument and Data Banks': 'record/data',
}
for title, target in cards.items():
    present = title in hub and target in hub
    print('hub card:', title, '->', target, 'OK' if present else 'MISSING')
    ok = ok and present

# the counts are refreshed (the next run number after the record's last stamp)
count_ok = '495 stamped runs' in hub and 'Runs 106-495' in hub
print('hub counts refreshed to 495:', count_ok)
ok = ok and count_ok

# no em/en dashes in the hub, the new paper-form, or the new data banks
for f in ['index.html', 'record/data/bridge_s3d3_cut_topology_paper_form.md',
          'record/data/s2_pairwise.json', 'record/data/lpq_nonvacuity.json',
          'record/data/dag_sweep_results.json', 'record/data/s2_trajectory.json',
          'record/data/intersection_check.json', 'record/data/n16_pairwise.json']:
    s = Path(f).read_text(encoding='utf-8', errors='replace')
    dashes = ('\u2014' in s) or ('\u2013' in s)
    print(f, 'no em/en dashes:', not dashes)
    ok = ok and not dashes

# THE SYNC-HAZARD VERIFICATION (the run-486 incident's fix): the workspace master's
# five patches present, and the repo copy byte-identical to it
master = Path('rung_npar.py').read_text(encoding='utf-8', errors='replace')
patches = {
    "import gc": 'import gc' in master,
    'RUN-469 MEMORY PATCH': 'RUN-469 MEMORY PATCH' in master,
    'RUN-486 VISIBILITY PATCH': 'RUN-486 VISIBILITY PATCH' in master,
    'GREEDY-FIRST': 'GREEDY-FIRST' in master,
    'cover-cause': 'cover-cause' in master,
}
for marker, present in patches.items():
    print('rung_npar.py patch marker:', marker, 'OK' if present else 'WIPED')
    ok = ok and present
repo_npar = Path('PvNP-Lean/runs/instruments/rung_npar.py')
match = repo_npar.exists() and Path('rung_npar.py').read_bytes() == repo_npar.read_bytes()
print('rung_npar.py repo copy matches the patched master:', 'OK' if match else 'MISMATCH/MISSING')
ok = ok and match

# the repo copies match (post-publish the site pages + data land in PvNP-Lean)
repo_checks = [
    ('PvNP-Lean/docs/bridge_s3d3_cut_topology.html', 'bridge_s3d3_cut_topology.html'),
    ('PvNP-Lean/docs/index.html', 'index.html'),
    ('PvNP-Lean/docs/record.html', 'record.html'),
    ('PvNP-Lean/record/data/bridge_s3d3_cut_topology_paper_form.md', 'record/data/bridge_s3d3_cut_topology_paper_form.md'),
    ('PvNP-Lean/record/data/s2_pairwise.json', 'record/data/s2_pairwise.json'),
    ('PvNP-Lean/record/data/lpq_nonvacuity.json', 'record/data/lpq_nonvacuity.json'),
    ('PvNP-Lean/record/data/dag_sweep_results.json', 'record/data/dag_sweep_results.json'),
    ('PvNP-Lean/record/data/s2_trajectory.json', 'record/data/s2_trajectory.json'),
    ('PvNP-Lean/record/data/intersection_check.json', 'record/data/intersection_check.json'),
    ('PvNP-Lean/record/data/n16_pairwise.json', 'record/data/n16_pairwise.json'),
    ('PvNP-Lean/record/data/antimult_check.json', 'record/data/antimult_check.json'),
    ('PvNP-Lean/record/TETHER_VPVNP_TRANSFER_RECORD.md', 'TETHER_VPVNP_TRANSFER_RECORD.md'),
    ('PvNP-Lean/lean/LeanReceipts/Block5h.lean', 'LeanReceipts/LeanReceipts/Block5h.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5i.lean', 'LeanReceipts/LeanReceipts/Block5i.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5j.lean', 'LeanReceipts/LeanReceipts/Block5j.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block5l.lean', 'LeanReceipts/LeanReceipts/Block5l.lean'),
    ('PvNP-Lean/lean/LeanReceipts/Block2.lean', 'LeanReceipts/LeanReceipts/Block2.lean'),
    ('PvNP-Lean/runs/instruments/s2_pairwise.py', 'PvNP-Lean/runs/instruments/s2_pairwise.py'),
    ('PvNP-Lean/runs/instruments/lpq_nonvacuity.py', 'PvNP-Lean/runs/instruments/lpq_nonvacuity.py'),
    ('PvNP-Lean/runs/instruments/dag_sweep.py', 'PvNP-Lean/runs/instruments/dag_sweep.py'),
    ('PvNP-Lean/runs/instruments/antimult_check.py', 'antimult_check.py'),
    ('PvNP-Lean/runs/instruments/pairing_graph.py', 'pairing_graph.py'),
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

# n16_pairwise.py: in flight at the stamp, landed since - its presence is the expected
# landed state now (the recovered-rows pairwise instrument, run 493B's N16PAIRWISE)
print('n16_pairwise.py landed:',
      'OK (present)' if Path('PvNP-Lean/runs/instruments/n16_pairwise.py').exists() else 'MISSING (still in flight)')

# the stamp note in the repo README carries the Docs-4 refresh
readme = Path('PvNP-Lean/README.md').read_text(encoding='utf-8')
stamp_ok = 'Docs-4 refresh banked' in readme and 'Block5h' in readme
print('README stamp note refreshed:', stamp_ok)
ok = ok and stamp_ok

print('ALL OK' if ok else 'PROBLEMS FOUND')
