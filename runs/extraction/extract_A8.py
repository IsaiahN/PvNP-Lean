"""Extract the explicit 16-point antichecker set for SAT_8 vs 1-term DNFs (deterministic re-run)."""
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

# deterministic greedy (restart 0 behavior: errs[0] each step), same as the recorded run's first restart
A = []
verdict = None
for step in range(250):
    onA = [x for x in A if T[x] == 1]
    offA = [x for x in A if T[x] == 0]
    pats = max_patterns_avoiding(offA, n)
    cover = find_cover(onA, pats, 1)
    if cover is None:
        verdict = 'WITNESS'
        break
    errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
    if not errs:
        verdict = 'COLLAPSE'
        break
    A.append(errs[0])
print("verdict:", verdict, "size:", len(A))
print("A =", A)
print("labels:", [T[x] for x in A])
