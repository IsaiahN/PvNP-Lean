"""Build the PvNP-Lean repo folder from the workspace: copy the relevant files, organized;
exclude the Riemann project and unrelated bulk; scrub Riemann mentions from the repo copies
(the master workspace record stays intact)."""
import shutil
from pathlib import Path

SRC = Path(r'C:\Users\Admin\Desktop\decode')
DST = SRC / 'PvNP-Lean'
DST.mkdir(exist_ok=True)

def cp(rel_src, rel_dst):
    s, d = SRC / rel_src, DST / rel_dst
    d.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(s, d)

# ---------- lean package (no build artifacts) ----------
lean_files = [
    'LeanReceipts/LeanReceipts/Statement.lean',
    'LeanReceipts/LeanReceipts/Solution.lean',
    'LeanReceipts/LeanReceipts/Rung2.lean',
    'LeanReceipts/LeanReceipts/Rung3.lean',
    'LeanReceipts/LeanReceipts/Rung4.lean',
    'LeanReceipts/LeanReceipts/Rung5.lean',
    'LeanReceipts/LeanReceipts/Rung6.lean',
    'LeanReceipts/LeanReceipts/Chunk12.lean',
    'LeanReceipts/LeanReceipts/Challenge.lean',
    'LeanReceipts/lakefile.toml',
    'LeanReceipts/lean-toolchain',
    'LeanReceipts/README.md',
    'LeanReceipts/CheckRung2.lean',
    'LeanReceipts/CheckRung3.lean',
    'LeanReceipts/CheckRung4.lean',
    'LeanReceipts/CheckRung5.lean',
    'LeanReceipts/CheckRung6.lean',
]
import glob, os
for extra in glob.glob('LeanReceipts/scripts/*.lean'):
    lean_files.append(extra.replace('\\', '/'))
for f in lean_files:
    s = SRC / f
    if s.exists():
        cp(f, 'lean/' + f.split('LeanReceipts/', 1)[1])
print('lean package copied')

# ---------- record + data ----------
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
data_txt = [
    'TETHER_sensitivity_and_depth8.txt',
    'TETHER_contact_object_truth_table.txt',
    'TETHER_recursive_cut.txt',
    'TETHER_composition_closure.txt',
    'TETHER_config_space_corrected2.txt',
    'TETHER_toy_complement.txt',
    'TETHER_toy_witness_instantiation.txt',
    'TETHER_toy_witness_instantiation.txt',
    'adversaries.txt',
    'magnification.txt',
    'figures_text.txt',
    'tables_extract.txt',
    'conditional_worlds.txt',
    'spine_full_composition_path.txt',
    'svg_footer_archive.txt',
    'rung12_certificate.txt',
    'rung12_certificate.json',
]
for f in set(data_txt):
    if (SRC / f).exists():
        cp(f, 'record/data/' + f)
print('record + data copied')

# ---------- runs ----------
run_map = {
    'extraction': ['extract_A8.py', 'extract_n10.py', 'rung3_extract.py', 'rung4_extract.py',
                   'rung4_lp.py', 'rung_lp.py', 'probe177.py'],
    'toy': ['run177_toy_witness.py', 'brute_force_all_open.py', 'brute_force_composition.py', 'brute_force_conditionals.py'],
    'generators': ['gen_rung2.py', 'gen_rung2_v2.py', 'gen_rung2_v3.py', 'gen_rung2_v4.py', 'gen_rung2_v5.py',
                   'gen_rung2_v6.py', 'gen_rung2_v8.py', 'gen_rung2_v9.py', 'gen_rung2_v10.py',
                   'gen_rung2_final.py', 'gen_rung3.py', 'gen_rung4.py', 'gen_rung5.py', 'make_rung_lp.py'],
    'closures': ['close_run18.py', 'close_run180.py', 'close_run181.py', 'close_run182.py', 'close_run183.py',
                 'close_run184.py', 'close_run185.py', 'close_run186_completion.py', 'close_ladder_beat.py',
                 'close_run189.py', 'close_run190.py'],
    'verification': ['verify_rung4_bug.py', 'fix_run184_integration.py', 'fix_svg_footer.py', 'make_svg_check.py'],
    'build': ['build_rung_nav.py'],
    'publish': ['publish_repo.py', 'build_repo.py', 'enable_pages.py', 'inject_nav.py',
                'convert_docs.py', 'make_hub.py', 'scrub_repo_html.py'],
}
count = 0
for sub, files in run_map.items():
    for f in files:
        if (SRC / f).exists():
            cp(f, 'runs/' + sub + '/' + f)
            count += 1
print('runs copied:', count)

print('scaffold complete')
