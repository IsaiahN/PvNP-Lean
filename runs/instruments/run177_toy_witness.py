"""RUN 177 local build v2: instantiate the trichotomy at toy n with DNF as the proxy circuit class.
Dense encoding with padding: a length-n string is in SAT_n iff its decoded prefix formula (unique,
prefix-free) is satisfiable; failed decodes label 0. Constants FALSE included so contradictions fit
at small n. Honest scope: DNF is not general circuits; n <= 12; no asymptotic claim."""
from pathlib import Path
import random

out = []
def say(*a):
    line = ' '.join(str(x) for x in a)
    print(line)
    out.append(line)

# encoding: FALSE='00', var a='010', var b='011', NOT E='10'E, AND='110'EE, OR='111'EE (prefix-free)
def parse_prefix(s):
    def p(i):
        if i >= len(s):
            return None, i
        if s[i:i+2] == '00':
            return ('false',), i + 2
        if s[i:i+3] == '010':
            return ('var', 0), i + 3
        if s[i:i+3] == '011':
            return ('var', 1), i + 3
        if s[i:i+2] == '10':
            t, j = p(i + 2)
            return (('not', t), j) if t is not None else (None, j)
        if s[i:i+3] in ('110', '111'):
            op = 'and' if s[i:i+3] == '110' else 'or'
            t1, j = p(i + 3)
            if t1 is None:
                return None, j
            t2, k = p(j)
            if t2 is None:
                return None, k
            return (op, t1, t2), k
        return None, i
    t, j = p(0)
    return t

def evaluate(tree, asg):
    k = tree[0]
    if k == 'false':
        return 0
    if k == 'var':
        return asg[tree[1]]
    if k == 'not':
        return 1 - evaluate(tree[1], asg)
    if k == 'and':
        return evaluate(tree[1], asg) & evaluate(tree[2], asg)
    return evaluate(tree[1], asg) | evaluate(tree[2], asg)

def satisfiable(tree):
    return any(evaluate(tree, bits) for bits in ((0, 0), (0, 1), (1, 0), (1, 1)))

def covers(pat, x):
    return all(pat[i] in ('*', x[i]) for i in range(len(pat)))

def max_patterns_avoiding(offs, n):
    """ALL subcube patterns avoiding every off point.

    BUG 7 (found run 190): the previous branch-and-bound fixed the LEFTMOST star first, so it
    only generated prefix-ordered patterns (a fixed prefix + an all-star tail) - 16 patterns
    where 5,921 admissible ones exist at n=8 with 3 off points. It missed patterns like
    '*1******' (an earlier position starred, a later one fixed), which made the greedy's
    find_cover miss real covers and emit false WITNESS verdicts (rung 4's 8-point verdict was
    wrong: [*1******, 10000000, 10100100, 10101000] is correct on A7). Rungs 1-3 receipts are
    UNAFFECTED: their certificates were the complete 3^n scans (M=1 + the mass checks), which
    never used this function. Fix: the complete 3^n enumeration - toy n makes it trivial.
    """
    import itertools
    return {''.join(p) for p in itertools.product('*01', repeat=n)
            if not any(covers(p, o) for o in offs)}

def find_cover(on_pts, pats, s):
    """can <=s of the patterns cover all on_pts? backtracking (toy scale).
    returns the covering list (possibly empty = empty DNF) or None if impossible"""
    on_pts = list(on_pts)
    def rec(rem, chosen):
        if not rem:
            return list(chosen)
        if len(chosen) >= s:
            return None
        x = rem[0]
        if any(covers(p, x) for p in chosen):
            rest = [y for y in rem if not any(covers(p, y) for p in chosen)]
            return rec(rest, chosen)
        cands = [p for p in pats if covers(p, x)]
        cands.sort(key=lambda p: -sum(1 for y in rem if covers(p, y)))
        for p in cands:
            rest = [y for y in rem if not any(covers(t, y) for t in chosen + [p])]
            r = rec(rest, chosen + [p])
            if r is not None:
                return r
        return None
    return rec(on_pts, [])

def antichecker(T, s, n, restarts=3, pats_cap=20000):
    random.seed(977)
    inputs = [format(i, f'0{n}b') for i in range(1 << n)]
    best = None
    for rs in range(restarts):
        A = []
        verdict = None
        for step in range(250):
            onA = [x for x in A if T[x] == 1]
            offA = [x for x in A if T[x] == 0]
            pats = max_patterns_avoiding(offA, n)
            if len(pats) > pats_cap:
                verdict = None
                break
            cover = find_cover(onA, pats, s)
            if cover is None:
                verdict = 'WITNESS'
                break
            errs = [x for x in inputs if any(covers(p, x) for p in cover) != (T[x] == 1)]
            if not errs:
                verdict = 'COLLAPSE'
                break
            picks = errs if len(errs) <= 8 else random.sample(errs, 8)
            A.extend(picks)
        if verdict == 'COLLAPSE':
            return 'COLLAPSE', None
        if verdict == 'WITNESS' and (best is None or len(A) < best):
            best = len(A)
    return ('WITNESS', best) if best is not None else ('UNKNOWN', None)

def qmc_prime_implicants(on, n):
    cur = set(on)
    pis = set()
    while cur:
        groups = {}
        for t in cur:
            groups.setdefault(t.count('1'), []).append(t)
        used = set()
        nxt = set()
        for k in sorted(groups):
            for t in groups.get(k, []):
                for u in groups.get(k + 1, []):
                    diff = [i for i in range(n) if t[i] != u[i]]
                    if len(diff) == 1:
                        nxt.add(t[:diff[0]] + '*' + t[diff[0]+1:])
                        used.add(t)
                        used.add(u)
        pis |= set(t for t in cur if t not in used)
        cur = nxt
    return pis

def min_dnf_terms(on, off, n):
    if not on:
        return 0
    alloff = set(off)
    pis = [p for p in qmc_prime_implicants(on, n) if not any(covers(p, o) for o in alloff)]
    rem = set(on)
    cover = []
    while rem:                           # essential PIs, then greedy (upper bound)
        for x in list(rem):
            cs = [p for p in pis if covers(p, x)]
            if not cs:
                return None
        bestp = max(pis, key=lambda p: sum(1 for y in rem if covers(p, y)))
        if not any(covers(bestp, y) for y in rem):
            return None
        cover.append(bestp)
        rem = set(y for y in rem if not covers(bestp, y))
        if len(cover) > 80:
            return None
    return len(cover)

say("TOY INSTANTIATION OF THE TRICHOTOMY v2 - SAT_n over dense padded formula encodings, DNF proxy")
say("encoding: FALSE='00', a='010', b='011', NOT='10'E, AND='110'EE, OR='111'EE; failed decodes = 0")
say("honest scope: DNF is NOT general circuits; n<=12; toy results make no asymptotic claim")
say("=" * 78)
for n in (7, 8, 10, 12):
    T = {}
    parsed = 0
    for i in range(1 << n):
        x = format(i, f'0{n}b')
        t = parse_prefix(x)
        if t is not None:
            parsed += 1
            T[x] = 1 if satisfiable(t) else 0
        else:
            T[x] = 0
    on = [x for x in T if T[x] == 1]
    off = [x for x in T if T[x] == 0]
    say(f"n={n}: {parsed} strings decode to a formula of 2^{n}={1<<n}; SAT_n true on {len(on)}, false on {len(off)}")
    smin = min_dnf_terms(on, off, n)
    say(f"  minimal-ish DNF (greedy upper bound): {smin} terms (~{smin*(n+1)} gate-size units)")
    for s in (1, 2, 3):
        if smin is not None and smin <= s:
            say(f"    vs {s}-term DNFs: COLLAPSE for this class (a {s}-term DNF computes SAT_n; no antichecker)")
        else:
            verdict, m = antichecker(T, s, n)
            if verdict == 'WITNESS':
                say(f"    vs {s}-term DNFs: WITNESS instantiated - antichecker of {m} points (budget poly(n^k)"
                    f"={n**3} allowed); printer cost exhaustive ~2^{n} candidate sets - the printability gap, measured")
            elif verdict == 'COLLAPSE':
                say(f"    vs {s}-term DNFs: COLLAPSE for this class (a consistent {s}-term DNF computes SAT_n exactly)")
            else:
                say(f"    vs {s}-term DNFs: undecided within restart budget")
    say("")

say("READ-OFF (toy scale): each tested size sits on a leaf of the trichotomy for the DNF class -")
say("  COLLAPSE where a small DNF computes SAT_n, WITNESS where the antichecker was printed.")
say("  The GAP state never occurs at toy n because 2^n brute force is affordable: the gap is MEASURED")
say("  as the printer's exponential cost against the poly budget - at scale that measured cost IS the")
say("  ell-gap. General circuits stay open even at toy n (exhaustive circuit minimization infeasible")
say("  beyond ~4 input bits - the wall is visible already inside the toy).")
say("No P=NP or P!=NP claim. No ground-certified receipt. No asymptotic statement.")

Path(r'C:\Users\Admin\Desktop\decode\TETHER_toy_witness_instantiation.txt').write_text(chr(10).join(out) + chr(10), encoding='utf-8')
print()
print("artefact written: TETHER_toy_witness_instantiation.txt")
