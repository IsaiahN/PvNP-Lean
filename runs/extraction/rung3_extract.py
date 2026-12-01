"""RUNG THREE extraction (record plan: the 24-point set + 3-cube duality).
Same method as run 186's A5 (the deterministic restart-0 greedy, errs[0] rule), at s=3:
grow the point set A until no 3-term DNF (3 admissible subcubes) is correct on it.
Then the complete dual-certificate scan: M = max ON-overlap over ALL 3^8 subcubes avoiding
the OFF points; the mass check #ON > 3*M. The admissible-restriction is WLOG for correct
DNFs (a correct DNF's every term avoids every OFF point, else it errs there)."""
src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 8
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)
print("SAT_8 ON-count:", sum(T.values()), "OFF-count:", (1 << n) - sum(T.values()))

# ---- the greedy at s=3 ----
A = []
verdict = None
prev_cover = None
for step in range(400):
    onA = [x for x in A if T[x] == 1]
    offA = [x for x in A if T[x] == 0]
    pats = max_patterns_avoiding(offA, n)
    cover = find_cover(onA, pats, 3)
    if cover is None:
        verdict = 'WITNESS'
        break
    errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
    if not errs:
        verdict = 'COLLAPSE'
        break
    prev_cover = (len(A), list(cover))
    A.append(errs[0])

print("verdict:", verdict, "size:", len(A))
print("A =", A)
print("labels:", [T[x] for x in A])
on_pts = [x for x in A if T[x] == 1]
off_pts = [x for x in A if T[x] == 0]
print("ON (%d):" % len(on_pts), on_pts)
print("OFF(%d):" % len(off_pts), off_pts)
print("prev step (still 3-coverable):", prev_cover)

# ---- the complete dual scan: M over all 3^8 subcubes avoiding the OFF points ----
best = None
adm = 0
for m in range(3 ** n):
    pat = []
    v = m
    for _ in range(n):
        pat.append('*01'[v % 3]); v //= 3
    if any(covers(pat, o) for o in off_pts):
        continue
    adm += 1
    k = sum(1 for x in on_pts if covers(pat, x))
    if best is None or k > best[0]:
        best = (k, ''.join(pat))
M, bestpat = best
print("admissible subcubes:", adm)
print("M (max ON overlap over admissible subcubes):", M, "at pattern", bestpat)
mass = len(on_pts)
print("mass = %d ; 3*M = %d ; mass > 3*M: %s" % (mass, 3 * M, mass > 3 * M))

# ---- the direct re-verification: no 3 admissible cubes cover the ON points ----
pats = max_patterns_avoiding(off_pts, n)
print("re-check find_cover(on, pats, 3) is None:", find_cover(on_pts, pats, 3) is None)

# ---- the witness property, brute: EVERY 3-term DNF over ALL 3^8 patterns errs on A ----
# (a correct 3-term DNF's terms all avoid the OFF points, so the admissible scan is complete;
#  this cross-check enumerates the admissible pattern set and re-runs the cover search.)
import itertools
bad = []
for trio in itertools.combinations(sorted(pats), 3):
    if all(any(covers(p, x) for p in trio) for x in on_pts):
        bad.append(trio)
        break
print("any admissible 3-trio covering all ON points:", bool(bad))
