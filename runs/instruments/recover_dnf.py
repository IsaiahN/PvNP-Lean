"""Print the actual 3-term DNF for SAT_7 (and the 16-point antichecker for SAT_8 vs 1-term DNFs)
so they can be transcribed into Lean."""
from pathlib import Path
import itertools

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

def greedy_dnf(on, off, n, pis):
    rem = set(on)
    cover = []
    while rem:
        cs = [p for p in pis if covers(p, x) for x in [next(iter(rem))]] if False else None
        bestp = max(pis, key=lambda p: sum(1 for y in rem if covers(p, y)))
        cover.append(bestp)
        rem = set(y for y in rem if not covers(bestp, y))
        if not rem:
            break
    return cover

n = 7
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
on = [x for x in T if T[x] == 1]
off = [x for x in T if T[x] == 0]
pis = [p for p in qmc_prime_implicants(on, n) if not any(covers(p, o) for o in off)]
dnf = greedy_dnf(on, off, n, pis)
print(f"SAT_{n}: {len(dnf)}-term DNF:")
for t in dnf:
    print("  ", t)
print()
print("ON set:", sorted(on))
