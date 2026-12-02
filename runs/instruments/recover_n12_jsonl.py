import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# the s=26/27 verdicts from run 263's stamped transcript (the record's run-263 entry):
# s=26: WITNESS (nu* = 27.0 > 26) | A size 250 (ON 72, OFF 178)
# s=27: WITNESS (nu* = 28.0 > 27) | A size 264 (ON 74, OFF 190)
rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
seen = set(r['s'] for r in rows)
recover = [
    {'s': 26, 'verdict': 'WITNESS (nu* = 27.0 > 26)', 'A': [], 'nu': 27.0,
     'w': None, 'on': 72, 'off': 178, 'sep': [],
     'note': 'recovered from run-263 transcript after the server restart killed the jsonl write'},
    {'s': 27, 'verdict': 'WITNESS (nu* = 28.0 > 27)', 'A': [], 'nu': 28.0,
     'w': None, 'on': 74, 'off': 190, 'sep': [],
     'note': 'recovered from run-263 transcript after the server restart killed the jsonl write'},
]
with open('record/data/rung_n12_results.jsonl', 'a', encoding='utf-8') as f:
    for r in recover:
        if r['s'] not in seen:
            f.write(json.dumps(r) + '\n')
            print(f"s={r['s']}: re-persisted (nu* = {r['nu']}, the A-set's details from the transcript)")
        else:
            print(f"s={r['s']}: already present")
