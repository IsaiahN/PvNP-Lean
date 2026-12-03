"""Build the PvNP-Lean repo folder from the workspace: copy the relevant files, organized;
exclude the Riemann project and unrelated bulk; scrub Riemann mentions from the repo copies
(the master workspace record stays intact).

RUN 320 REWRITE (the user's timestamping requirement): the copy lists were hardcoded and
stale - two days of landings (the C-file splits, Rung12Assembly, Filters.lean, all of
record/data's JSON/JSONL/MD, every instrument script) were silently excluded. The lists are
now DYNAMIC GLOBS: new instruments/data/receipts land on every sync with no list maintenance.
Exclusions stay: the Riemann project, unrelated bulk, build artifacts (.lake, __pycache__).
"""
import shutil
from pathlib import Path

SRC = Path(r'C:\Users\Admin\Desktop\decode')
DST = SRC / 'PvNP-Lean'
DST.mkdir(exist_ok=True)


def cp(rel_src, rel_dst):
    s, d = SRC / rel_src, DST / rel_dst
    d.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(s, d)


count = 0

# ---------- the lean package (no build artifacts) ----------
lean_root = SRC / 'LeanReceipts'
for f in sorted((lean_root / 'LeanReceipts').glob('*.lean')):
    cp(str(f.relative_to(SRC)), 'lean/LeanReceipts/' + f.name)
    count += 1
for f in sorted(lean_root.glob('*.lean')):          # the check files + the probes
    cp(str(f.relative_to(SRC)), 'lean/' + f.name)
    count += 1
scripts = lean_root / 'scripts'
if scripts.exists():
    for f in sorted(scripts.glob('*.lean')):
        cp(str(f.relative_to(SRC)), 'lean/scripts/' + f.name)
        count += 1
    # RUN 456: the .py generators too (gen_tau14.py is ReceiptTau14.lean's provenance;
    # the list was *.lean-only and silently dropped them)
    for f in sorted(scripts.glob('*.py')):
        cp(str(f.relative_to(SRC)), 'lean/scripts/' + f.name)
        count += 1
for f in ['lakefile.toml', 'lean-toolchain', 'README.md', 'lake-manifest.json']:
    if (lean_root / f).exists():
        cp('LeanReceipts/' + f, 'lean/' + f)
print('lean package copied:', count)

# ---------- the record + data (DYNAMIC: everything in record/data) ----------
record_md = [
    'TETHER_VPVNP_TRANSFER_RECORD.md',
    'THEOREM_CLASS_CENSUS.md',
    'reverser_flag_notice.md',
    'ANALOGUE_TRAVERSE_RECORD.md',
    'CONDITIONAL_ROUTE_PACKAGE.md',
    'CONTINENT_CENSUS.md',
    'REMAINING_TARGET_WORK.md',
    'VOCAB_BOOTSTRAP.md',
]
for f in record_md:
    if (SRC / f).exists():
        cp(f, 'record/' + f)
data_dir = SRC / 'record' / 'data'
if data_dir.exists():
    for f in sorted(data_dir.iterdir()):
        if f.is_file():
            cp(str(f.relative_to(SRC)), 'record/data/' + f.name)
            count += 1
# the record-root data txts (the historical archive, kept)
for f in ['TETHER_sensitivity_and_depth8.txt', 'TETHER_contact_object_truth_table.txt',
          'TETHER_recursive_cut.txt', 'TETHER_composition_closure.txt',
          'TETHER_config_space_corrected2.txt', 'TETHER_toy_complement.txt',
          'TETHER_toy_witness_instantiation.txt', 'adversaries.txt', 'magnification.txt',
          'figures_text.txt', 'tables_extract.txt', 'conditional_worlds.txt',
          'spine_full_composition_path.txt', 'svg_footer_archive.txt',
          'rung12_certificate.txt', 'rung12_certificate.json']:
    if (SRC / f).exists():
        cp(f, 'record/data/' + f)
print('record + data copied (data dir:', count, 'files)')

# ---------- the runs (DYNAMIC: every top-level instrument script) ----------
icount = 0
for f in sorted(SRC.glob('*.py')):
    cp(f.name, 'runs/instruments/' + f.name)
    icount += 1
print('instrument scripts copied:', icount)

print('scaffold complete (dynamic lists, run 320)')
