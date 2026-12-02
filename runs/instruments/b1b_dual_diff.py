"""B1b's OPENING MOVE (run 340): the dual-diff census — the re-solve mechanism's
empirical form, read directly from the record.

B1b's target: the slack guarantee's mechanism (the re-solve that gains +1 per
integral rung). The record has the ACTUAL dual weight-maps at every rung — the
diff of consecutive pairs IS what the re-solve did. This census: for each
consecutive rung pair (s, s+1) at n=12 and n=14: the new support points (with
their entering weights), the departed points, and the weight-changes of the
persisting points — the mechanism's shape, class-level (the whole ladder, not
per-instance hunts). No P vs NP claim.
"""
import json
import sys
from collections import Counter
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")


def snap(w):
    for denom in (2, 3, 4, 6):
        for k in range(denom + 1):
            if abs(w - k / denom) < 1e-3:
                return k / denom
    raise ValueError(f"unsnappable {w}")


def load_ladder(name):
    rows = [json.loads(l) for l in
            (Path("record/data") / name).read_text(encoding="utf-8").splitlines()
            if l.strip()]
    rows = [r for r in rows if r.get("w")]
    rows.sort(key=lambda r: r["s"])
    out = {}
    for r in rows:
        out[r["s"]] = {int(k, 2): snap(float(v)) for k, v in r["w"].items()}
    return out


def census(name):
    ladder = load_ladder(name)
    ss = sorted(ladder)
    print(f"== {name}: {len(ss)} rungs s={ss[0]}..{ss[-1]}")
    shapes = Counter()
    for s1, s2 in zip(ss, ss[1:]):
        w1, w2 = ladder[s1], ladder[s2]
        entered = {p: w2[p] for p in w2 if p not in w1}
        departed = [p for p in w1 if p not in w2]
        changed = {p: (w1[p], w2[p]) for p in w1 if p in w2 and w1[p] != w2[p]}
        kept = len(w1) - len(departed) - len(changed)
        shape = (f"enter={len(entered)},depart={len(departed)},change={len(changed)},keep={kept}")
        shapes[shape] += 1
        ent_w = Counter(entered.values())
        print(f"  s={s1:2d}->{s2:2d}: {shape} | entered-weights {dict(ent_w)} "
              f"| changes {list(changed.values())[:6]}{'...' if len(changed) > 6 else ''}")
    print("  -- the shape census:")
    for shape, c in shapes.most_common():
        print(f"     {c:3d}x {shape}")
    return shapes


if __name__ == "__main__":
    census("rung_n12_results.jsonl")
    print()
    census("rung_n14_results.jsonl")
