import json
d = json.load(open(r'C:\Users\Admin\Desktop\decode\record\data\q1b_intersection_results.json', encoding='utf-8'))
print('runtime', d['meta']['runtime_total_s'])
for r in d['runs']:
    if r.get('skipped'):
        print(f"n={r['n']} s={r['s']}: SKIPPED")
        continue
    rows = r['steps']
    mi = sum(1 for x in rows if x['misclassAt_firstErr'])
    ec = sum(1 for x in rows if x['errsChoice'])
    fr = sum(1 for x in rows if x['freshPointExists'])
    match = all(x['firstErr_matches_A'] for x in rows)
    print(f"n={r['n']} s={r['s']}: steps={len(rows)} firstErr==A[k] all={match} | "
          f"MisclassAt@fe TRUE at {mi}/{len(rows)} | ErrsChoice TRUE at {ec}/{len(rows)} | "
          f"freshPointExists TRUE at {fr}/{len(rows)} | max valid pairs "
          f"{max(x['pairs_defeating_cert'] for x in rows)}")
