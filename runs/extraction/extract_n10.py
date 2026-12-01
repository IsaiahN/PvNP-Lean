"""Extract the n=10 objects for kernel certification: the 14-term DNF and the restart-0 antichecker set."""
src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 10
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
on = [x for x in T if T[x] == 1]
off = [x for x in T if T[x] == 0]

pis = [p for p in qmc_prime_implicants(on, n) if not any(covers(p, o) for o in off)]
cover = []
rem = set(on)
while rem:
    bestp = max(pis, key=lambda p: sum(1 for y in rem if covers(p, y)))
    cover.append(bestp)
    rem = set(y for y in rem if not covers(bestp, y))
print(f"SAT_{n} DNF: {len(cover)} terms")
for t in cover:
    print("  ", t)

# deterministic restart-0 antichecker
inputs = sorted(T)
A = []
verdict = None
for step in range(250):
    onA = [x for x in A if T[x] == 1]
    offA = [x for x in A if T[x] == 0]
    pats = max_patterns_avoiding(offA, n)
    c = find_cover(onA, pats, 1)
    if c is None:
        verdict = 'WITNESS'
        break
    errs = [x for x in inputs if (any(covers(p, x) for p in c)) != (T[x] == 1)]
    if not errs:
        verdict = 'COLLAPSE'
        break
    A.append(errs[0])
print("antichecker:", verdict, "size:", len(A))
print("A10 =", A)
print("as ints:", [int(x, 2) for x in A])
