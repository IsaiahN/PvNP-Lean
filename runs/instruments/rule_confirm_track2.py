# THE RULE-CONFIRM SESSION (the light-side beat work):
# Track 2's laws tested against the persisted per-shape entry table:
#   LAW A (FLAT-SHIFT): the naked-AND family's entries shift by ~+9 uniformly;
#                       the N(F)-argument shapes by ~+11.
#   LAW B (WRAPPER-DEPTH SHAPE-INVARIANCE): the shape-parameters (depth, conns,
#                       atoms, maxargs) identical across windows; only the
#                       entry-rung E shifts.
# TEST-FORM: for each shape, collect the per-window (n, E) rows; verify Law B's
# invariance exactly (the stored shape-params must match across n); then compute
# the pairwise shifts dE = E(n2)-E(n1) within each shape and check the family
# structure of the shift-distribution against Law A's prediction.
import json, sys
from pathlib import Path
from collections import defaultdict

sys.stdout.reconfigure(encoding="utf-8")
d = json.loads(Path("record/data/track2_shape_entries.json").read_text(encoding="utf-8"))

rows_by_shape = {k: v for k, v in d.items()}
print("shapes:", len(rows_by_shape))

# LAW B: invariance of the shape-parameters across windows
viol_b = []
for shape, rows in rows_by_shape.items():
    params = {(r["depth"], r["conns"], r["atoms"], r["maxargs"]) for r in rows}
    if len(params) > 1:
        viol_b.append((shape, params))
print("LAW B violations:", len(viol_b))
for s, p in viol_b[:5]:
    print("  VIOL", s, p)

# per-window n -> set of shapes; and per-shape entry by n
windows = sorted({r["n"] for rows in rows_by_shape.values() for r in rows})
print("windows:", windows)

# family classification: naked-AND forms vs N(F)-argument forms
# heuristic off the shape string: argument-forms mention F inside a wrapper
# (N(F), N(N(F)), ...); naked-AND are the pure negation chains over V plus the
# flat forms. Report both groups' shift-stats so the data picks the split.
def fam(shape: str) -> str:
    core = shape.strip()
    if "F" in core and "V" not in core:
        return "NF"
    if "V" in core and "F" not in core:
        return "V"
    return "MIX"

shifts = defaultdict(list)  # (n1, n2, family) -> [dE]
for shape, rows in rows_by_shape.items():
    ent = {r["n"]: r["E"] for r in rows}
    ns = sorted(ent)
    for i in range(len(ns)):
        for j in range(i + 1, len(ns)):
            n1, n2 = ns[i], ns[j]
            shifts[(n1, n2, fam(shape))].append(ent[n2] - ent[n1])

print("\nshift-distribution per window-pair and family:")
for key in sorted(shifts):
    v = sorted(shifts[key])
    mean = sum(v) / len(v)
    spread = max(v) - min(v)
    print(f"  {key[0]}->{key[1]} fam={key[2]:3s} count={len(v):3d} "
          f"min={v[0]:+d} max={v[-1]:+d} mean={mean:+.2f} spread={spread}")

# the Law A check: within (n1,n2,'V') and (n1,n2,'NF'), is the spread ~0?
print("\nLAW A verdicts (uniform-shift families have spread 0):")
for key in sorted(shifts):
    v = shifts[key]
    spread = max(v) - min(v)
    verdict = "UNIFORM" if spread <= 1 else ("NEAR" if spread <= 3 else "SCATTERED")
    print(f"  {key[0]}->{key[1]} {key[2]}: spread={spread} -> {verdict}")
