import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

for f in ['record/data/rung_n12_results.jsonl', 'record/data/rung_n14_results.jsonl']:
    print('===', f, '===')
    for l in Path(f).read_text(encoding='utf-8').splitlines():
        r = json.loads(l)
        extra = f"(ON {r['on']}, OFF {r['off']})" if 'on' in r else ''
        print(f"s={r['s']}: {r['verdict']}", extra)
