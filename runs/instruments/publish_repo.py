"""The repo sync + publish mechanism. Run this after every substantial Lean update:
  python publish_repo.py            -> sync everything into PvNP-Lean/ and commit locally
  python publish_repo.py --push     -> also push to GitHub (creates the repo via the API if
                                       a stored github.com credential exists)
"""
import shutil
import subprocess
import sys
from pathlib import Path

import build_repo  # re-copies lean/, record/, runs/ from the masters
import scrub_repo_html  # re-copies literature_graph.html into site/ and scrubs the RH row

ROOT = Path(r'C:\Users\Admin\Desktop\decode')
REPO = ROOT / 'PvNP-Lean'

# ---------- the site pages ----------
site_files = ['index.html', 'problem_space_graph.html', 'p_np_venn.html', 'proto_instrument.html',
              'record.html', 'census.html', 'receipts.html', 'truth_table.html', 'reversers.html', 'why.html',
              # RUN 428: the corrected-chain consolidation + the session's paper-form pages
              'corrected_chain.html', 'trackinvc_step.html',
              'bridge_circuit_substrate.html', 'bridge_br3_ac0_rung.html',
              # RUN 456: the docs refresh - the B6 pricing paper-form paged
              'bridge_br3cd_pricing.html',
              # RUN 473: the Docs-3 refresh - the S3 pricing paper-form paged
              'bridge_s3_pricing.html']
for f in site_files:
    src = ROOT / f
    if src.exists():
        dst = REPO / 'docs' / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        # literature_graph.html arrives pre-scrubbed via scrub_repo_html; copy the others raw
        if f != 'problem_space_graph.html':
            shutil.copy2(src, dst)
css_src = ROOT / 'pvnp.css'
css_dst = REPO / 'docs' / 'assets' / 'pvnp.css'
css_dst.parent.mkdir(parents=True, exist_ok=True)
shutil.copy2(css_src, css_dst)
# the LOCAL assets-copy too: the pages load assets/pvnp.css, and a stale local copy
# silently kills every late-file rule (the rail-links, the pills, the banner)
shutil.copy2(css_src, ROOT / 'assets' / 'pvnp.css')
print('docs synced')

# ---------- touch the README stamp ----------
# The note below is the glanceable status-line's tail: keep it current per run.
STAMP_NOTE = "the Docs-3 refresh banked (the hub and the site current at run 473: the S3 pricing paper-form paged - the crossing's map, the class gap, the three routes, the S3-D1/D2/D3 ladder - and the new Lean cards: Block5g the depth-4 mirror S3-D1 with the honest containment surprise, the class proof's three window receipts tau(14) >= 33 / tau(12) >= 10 / tau(10) >= 13, ReceiptTau12 and ReceiptTau10 the fractional-dual instances, WeakDualExt the scaled machinery, and Block2 section 9's flatness theorem pairRank_flat - the stall-side's proven boundary; the counts refreshed to 473 stamped runs, the data banks carried - s2_sweep_results.json, s2_placement.json, the dual-window pairs, antimult_check, tau_lit_census_rerun, pairing_graph); the session's landings since Docs-2: S3-D1 (the depth-4 encoding, the two-layer congruence, the mirror containment resistsD4_of_resistsRich - the D4 class functionally inside S2 at the gate-count measure), the class proof's window receipts banked, the flatness theorem closed (the pairing premise self-refutes at every fractional rung), the S2 sweep + the placement analysis banked (6 runs all WITNESS, the escape realized at n = 8); the lanes: S3-D2 the sharing test, the depth-4 census, K6 the LP formalization"
readme = REPO / 'README.md'
s = readme.read_text(encoding='utf-8')
import datetime
import re
stamp = 'Last updated: ' + datetime.date.today().strftime('%d %b %Y')
s = re.sub(r'Last updated: .*', stamp + ' (' + STAMP_NOTE + ')', s, count=1)
readme.write_text(s, encoding='utf-8')
print('README stamp:', stamp, '-', STAMP_NOTE)

# ---------- git ----------
def git(*args, cwd=REPO):
    r = subprocess.run(['git', *args], cwd=cwd, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()

if not (REPO / '.git').exists():
    print(git('init', '-b', 'main')[1])
    print(git('branch', '--show-current')[1])

print(git('add', '-A')[1] or 'staged')
import datetime
# RUN 320: the commit message carries the full timestamp + the record's latest run
# number - the per-commit timestamping the user asked for (was: a date-only stale msg).
now = datetime.datetime.now()
_last_run = 'run?'
try:
    _tail = (ROOT / 'TETHER_VPVNP_TRANSFER_RECORD.md').read_text(encoding='utf-8')[-4000:]
    import re as _re
    _runs = _re.findall(r'RUN (\d+)', _tail)
    if _runs:
        _last_run = 'run ' + _runs[-1]
except Exception:
    pass
msg = (f'Sync {now.strftime("%Y-%m-%d %H:%M")} ({_last_run}): the receipt layer, the run '
       'data, the record, and the site - P vs NP: OPEN.')
code, out = git('commit', '-m', msg)
print(out or 'nothing to commit')

if '--push' in sys.argv:
    # the stored github.com credential (Windows credential manager), if any.
    # GCM can pop interactive auth in a headless shell - force non-interactive and
    # tolerate the exit code as long as the password line appears.
    import os
    env = {**os.environ, 'GCM_INTERACTIVE': 'never', 'GIT_TERMINAL_PROMPT': '0'}
    cred_in = 'protocol=https\nhost=github.com\n\n'
    try:
        r = subprocess.run(['git', 'credential', 'fill'], input=cred_in,
                           capture_output=True, text=True, env=env, timeout=60)
    except subprocess.TimeoutExpired:
        print('credential fill timed out')
        sys.exit(0)
    token = None
    for line in (r.stdout + '\n' + r.stderr).splitlines():
        if line.startswith('password='):
            token = line.split('=', 1)[1]
    if not token:
        print('NO stored github.com credential: create the repo manually or install gh, '
              'then add the remote and push.')
        sys.exit(0)
    import json
    import urllib.request
    req = urllib.request.Request(
        'https://api.github.com/user/repos',
        data=json.dumps({'name': 'PvNP-Lean',
                         'description': 'The receipt layer of the tether record: Lean-certified '
                                        'rung receipts for the SAT-vs-DNF ladder. P vs NP: OPEN.',
                         'private': False}).encode(),
        headers={'Authorization': 'Bearer ' + token,
                 'Accept': 'application/vnd.github+json',
                 'User-Agent': 'pvnp-lean-sync'})
    try:
        with urllib.request.urlopen(req) as resp:
            print('repo created:', json.loads(resp.read()).get('full_name'))
    except Exception as e:
        print('repo create result:', e)
    # the user name for the remote URL
    req2 = urllib.request.Request('https://api.github.com/user',
                                  headers={'Authorization': 'Bearer ' + token,
                                           'User-Agent': 'pvnp-lean-sync'})
    with urllib.request.urlopen(req2) as resp:
        user = json.loads(resp.read())['login']
    remote = f'https://{user}:{token}@github.com/{user}/PvNP-Lean.git'
    git('remote', 'remove', 'origin')
    print(git('remote', 'add', 'origin', remote)[1] or 'remote set')
    print(git('push', '-u', 'origin', 'main')[1])
    print('pushed to', f'https://github.com/{user}/PvNP-Lean')
