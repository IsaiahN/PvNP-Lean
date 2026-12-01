"""RUNG FOUR extraction (s=4): the deterministic restart-0 greedy (the errs[0] rule) at n=8,
plus the complete dual-certificate scan (M = max ON-overlap over all 3^8 subcubes avoiding
the OFF points; the mass check #ON > 4*M). Same method as runs 186/189."""
src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 8
S = 4
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)

A = []
verdict = None
prev_cover = None
for step in range(600):
    onA = [x for x in A if T[x] == 1]
    offA = [x for x in A if T[x] == 0]
    pats = max_patterns_avoiding(offA, n)
    cover = find_cover(onA, pats, S)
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
print("prev step (still %d-coverable):" % S, prev_cover)

# ---- the complete dual scan ----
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
print("M (max ON overlap):", M, "at pattern", bestpat)
mass = len(on_pts)
print("mass = %d ; %d*M = %d ; mass > %d*M: %s" % (mass, S, S * M, S, mass > S * M))

# ---- the direct re-verification ----
pats = max_patterns_avoiding(off_pts, n)
print("re-check find_cover(on, pats, %d) is None:" % S, find_cover(on_pts, pats, S) is None)

# ---- the co-coverability table: for each ON pair, the max OFF-free room between them ----
# (the M=1 check per pair: is there an admissible subcube covering BOTH?)
import itertools
pair_cov = {}
for (x, y) in itertools.combinations(on_pts, 2):
    both = None
    for m in range(3 ** n):
        pat = []
        v = m
        for _ in range(n):
            pat.append('*01'[v % 3]); v //= 3
        if any(covers(pat, o) for o in off_pts):
            continue
        if covers(pat, x) and covers(pat, y):
            both = ''.join(pat); break
    pair_cov[(x, y)] = both
noco = [k for k, v in pair_cov.items() if v is None]
print("ON pairs with NO admissible co-covering cube (M=1 per pair):", len(noco), "of", len(pair_cov))
