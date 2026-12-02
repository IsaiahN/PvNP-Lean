# THE RULE-CONFIRM SESSION, PART 2 (the refined families):
# The 10->12 shifts group by TOP-LEVEL STRUCTURE, not by naked-AND vs NF:
#   plain-AND class      (A(x,y), x not negated):  shift +9  uniformly?
#   neg-first-AND class  (A(N(.),y)):              shift +11 uniformly?
#   OR class             (O(x,y)):                 shift +13/+14 by x-polarity?
#   pure-wrapper class   (N^k(V/F), V, F):         clamped at n12 (island floor E9)
# Also: the depth-law on pure negation chains (E = k+1 at n14, linear in depth).
# And the n12 island-clamp census: which shapes clamp to E9 at n12.
import json, sys
from pathlib import Path
from collections import defaultdict

sys.stdout.reconfigure(encoding="utf-8")
d = json.loads(Path("record/data/track2_shape_entries.json").read_text(encoding="utf-8"))
ent = {}
for shape, rs in d.items():
    ent[shape] = {r["n"]: r["E"] for r in rs}

def top_class(shape: str) -> str:
    if shape.startswith("A("):
        first = shape[2:].split(",")[0]
        return "AND-NEG1" if first.startswith("N(") else "AND"
    if shape.startswith("O("):
        first = shape[2:].split(",")[0]
        return "OR-NEG1" if first.startswith("N(") else "OR"
    return "WRAPPER"

shifts = defaultdict(list)
for shape, e in ent.items():
    if 10 in e and 12 in e:
        shifts[top_class(shape)].append((shape, e[12] - e[10]))

print("10->12 shift by top-structure class:")
for cls in sorted(shifts):
    v = sorted(shifts[cls], key=lambda t: t[1])
    vals = [x[1] for x in v]
    print(f"  {cls}: count={len(v)} vals={vals} spread={max(vals)-min(vals)}")

# THE ISLAND-CLAMP CENSUS at n12: pure wrappers and N(A(...)) double-negations
# all sitting at E9 - the island floor.
clamped = [s for s, e in ent.items() if e.get(12) == 9]
print(f"\nn12 E9-clamped shapes: {len(clamped)}")
print("  " + ", ".join(sorted(clamped)))

# THE DEPTH-LAW: pure negation chains N^k(F) / N^k(V): E vs k per window.
print("\npure negation chains (E by window):")
for base in ("F", "V"):
    s = base
    k = 0
    while s in ent:
        e = ent[s]
        print(f"  N^{k}({base}): " + " ".join(f"n{n}:E{e[n]}" for n in sorted(e)))
        s = f"N({s})"
        k += 1

# 12->14 with the clamp excised: only shapes whose n12 entry is NOT the clamp.
print("\n12->14 shifts, clamp-excluded (n12 E != 9):")
clean = []
for shape, e in ent.items():
    if 12 in e and 14 in e and e[12] != 9:
        clean.append((top_class(shape), shape, e[14] - e[12]))
bycls = defaultdict(list)
for cls, s, dv in clean:
    bycls[cls].append(dv)
for cls in sorted(bycls):
    v = sorted(bycls[cls])
    print(f"  {cls}: n={len(v)} vals={v} spread={max(v)-min(v)}")
