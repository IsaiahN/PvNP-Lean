import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('rung_n12.py')
s = p.read_text(encoding='utf-8')

# 1. the sys-import + the start-arg
old_head = "import itertools\nimport numpy as np"
new_head = "import sys as _sys\nimport json as _json\nimport itertools\nimport numpy as np"
assert old_head in s
s = s.replace(old_head, new_head)

# 2. the resume-start + the per-rung persistence
old_loop = "for s in range(1, 30):\n    A = []"
new_loop = ("S0 = int(_sys.argv[1]) if len(_sys.argv) > 1 else 1\n"
            "for s in range(S0, 30):\n    A = []")
assert old_loop in s
s = s.replace(old_loop, new_loop)

old_print = '''    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)})", flush=True)'''
new_print = old_print + '''
    with open('record/data/rung_n12_results.jsonl', 'a', encoding='utf-8') as _f:
        _f.write(_json.dumps({'s': s, 'verdict': verdict, 'A': A, 'nu': nu_out, 'w': w_out}) + chr(10))'''
assert old_print in s
s = s.replace(old_print, new_print)

p.write_text(s, encoding='utf-8')
print('rung_n12: the start-arg + the per-rung persistence added')
