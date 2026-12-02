import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

orig = Path('rung_n12.py').read_text(encoding='utf-8')
lines = orig.split('\n')
# the original's head: everything before the main per-s loop (line 71 = "for s in range(S0, 30):")
idx = next(i for i, l in enumerate(lines) if l.startswith('S0 =') or l.startswith('for s in range'))
head_block = '\n'.join(lines[:idx]).rstrip()

# the tail-loop's body (from "for s in range" to before the CAMPAIGN-print) - the greedy, indented one level for the function
tail_start = idx
# the body ends where the original's per-rung reporting starts (the on_pts line after the loop)
tail_end = next(i for i, l in enumerate(lines)
                if i > tail_start + 1 and l.startswith('    on_pts = [x for x in A if T[x] == 1]'))
tail_body = []
for l in lines[tail_start:tail_end]:
    if l.startswith('for s in range') or l.startswith('S0 ='):
        continue
    tail_body.append(l)
body_txt = '\n'.join(tail_body)

# de-indent: the body was at the loop's level (4-space) -> the function-body (keep as-is: 4-space = the function-body-level ✓)
new = '''"""The n=12 ladder campaign, PARALLEL-SWEEP form (run 215, rev 4).
The greedy is self-contained per-s, so the rungs are independent. The orchestrator spawns
each rung as its own SUBPROCESS (the single-mode run); a wave-queue caps the concurrency.
Usage: python rung_n12_par.py [S0] [S1] [workers]  (default: 9 .. 21, 4)
"""
''' + head_block + '''

def run_s(s):
    A = []
    verdict = None
    nu_out, w_out = None, None
''' + body_txt + '''
    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    sep = [x for x in on_pts if w_out and w_out.get(x, 0) > 0.4]
    r = {'s': s, 'verdict': verdict, 'A': A, 'nu': nu_out, 'w': w_out,
         'on': len(on_pts), 'off': len(off_pts), 'sep': sep}
    with open('record/data/rung_n12_results.jsonl', 'a', encoding='utf-8') as f:
        f.write(_json.dumps(r) + '\\n')
    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)})", flush=True)
    if sep:
        print(f"   non-zero-weight points ({len(sep)}): {sep}", flush=True)
    return r


if __name__ == '__main__':
    S0 = int(_sys.argv[1]) if len(_sys.argv) > 1 else 9
    S1 = int(_sys.argv[2]) if len(_sys.argv) > 2 else 21
    W = int(_sys.argv[3]) if len(_sys.argv) > 3 else 4
    if S1 - S0 == 1:
        run_s(S0)
    else:
        print(f'THE PARALLEL SWEEP: s = {S0}..{S1 - 1}, {W} concurrent workers', flush=True)
        import time as _t
        pending = list(range(S0, S1))
        running = []
        while pending or running:
            while pending and len(running) < W:
                k = pending.pop(0)
                p = subprocess.Popen([_sys.executable, os.path.abspath(_sys.argv[0]), str(k), str(k + 1)])
                running.append((k, p))
            still = []
            for k, p in running:
                if p.poll() is None:
                    still.append((k, p))
                elif p.returncode != 0:
                    print(f's={k}: EXITED {p.returncode}', flush=True)
            running = still
            if pending or running:
                _t.sleep(5)
        print('SWEEP COMPLETE', flush=True)
'''
# the _sys/_json/subprocess/os-imports: the head-block may lack them - ensure
need = []
for imp in ['import sys as _sys', 'import json as _json', 'import os', 'import subprocess']:
    if imp.split(' as ')[0].split()[1] not in head_block and imp not in head_block:
        need.append(imp)
if need:
    lines2 = new.split('\n')
    j = next(i for i, l in enumerate(lines2) if l.startswith('"""') and i > 3) + 1
    new = '\n'.join(lines2[:j]) + '\n' + '\n'.join(need) + '\n' + '\n'.join(lines2[j:])
Path('rung_n12_par.py').write_text(new, encoding='utf-8')
import ast
ast.parse(new)
print('rev4 written, syntax OK; added imports:', need)
