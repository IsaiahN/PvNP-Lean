"""probe: why does the antichecker greedy not converge? trace n=8, s=1."""
import random
random.seed(977)
exec(open(r'C:\Users\Admin\Desktop\decode\run177_toy_witness.py', encoding='utf-8').read().split('# ================== per-n instantiation')[0].split('out = []')[1].replace("def say(*a):\n    line = ' '.join(str(x) for x in a)\n    print(line)\n    out.append(line)", "", 1), globals()) if False else None

# rebuild pieces by importing the module namespace manually
import importlib.util
spec = importlib.util.spec_from_file_location("tw", r'C:\Users\Admin\Desktop\decode\run177_toy_witness.py')
# can't import cleanly (module runs the driver). Re-define the needed pieces here instead.
n = 8
def parse_prefix(s):
    def p(i):
        if i >= len(s): return None, i
        if s[i:i+2] == '00': return ('false',), i + 2
        if s[i:i+3] == '010': return ('var', 0), i + 3
        if s[i:i+3] == '011': return ('var', 1), i + 3
        if s[i:i+2] == '10':
            t, j = p(i + 2)
            return (('not', t), j) if t is not None else (None, j)
        if s[i:i+3] in ('110', '111'):
            op = 'and' if s[i:i+3] == '110' else 'or'
            t1, j = p(i + 3)
            if t1 is None: return None, j
            t2, k = p(j)
            if t2 is None: return None, k
            return (op, t1, t2), k
        return None, i
    t, j = p(0)
    return t
def evaluate(tree, asg):
    k = tree[0]
    if k == 'false': return 0
    if k == 'var': return asg[tree[1]]
    if k == 'not': return 1 - evaluate(tree[1], asg)
    if k == 'and': return evaluate(tree[1], asg) & evaluate(tree[2], asg)
    return evaluate(tree[1], asg) | evaluate(tree[2], asg)
def satisfiable(tree):
    return any(evaluate(tree, b) for b in ((0,0),(0,1),(1,0),(1,1)))
def covers(pat, x):
    return all(pat[i] in ('*', x[i]) for i in range(len(pat)))
def max_patterns_avoiding(offs, n):
    pats = set()
    def rec(pat, matching):
        if not matching:
            pats.add(pat); return
        stars = [i for i in range(n) if pat[i] == '*']
        if not stars: return
        i = stars[0]
        for b in ('0','1'):
            rec(pat[:i] + b + pat[i+1:], [o for o in matching if o[i] == b])
    rec('*' * n, list(offs))
    return pats
def find_cover(on_pts, pats, s):
    on_pts = list(on_pts)
    def rec(rem, chosen):
        if not rem: return True
        if len(chosen) >= s: return False
        x = rem[0]
        if any(covers(p, x) for p in chosen):
            rest = [y for y in rem if not any(covers(p, y) for p in chosen)]
            return rec(rest, chosen)
        cands = [p for p in pats if covers(p, x)]
        cands.sort(key=lambda p: -sum(1 for y in rem if covers(p, y)))
        for p in cands:
            rest = [y for y in rem if not any(covers(t, y) for t in chosen + [p])]
            if rec(rest, chosen + [p]):
                return True
        return False
    return rec(on_pts, [])

T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)
A = []
for step in range(25):
    onA = [x for x in A if T[x] == 1]
    offA = [x for x in A if T[x] == 0]
    pats = max_patterns_avoiding(offA, n)
    cover = find_cover(onA, pats, 1)
    if cover is None:
        print(f"step {step}: WITNESS reached, |A|={len(A)}")
        break
    cov = (lambda x: False) if cover is True else (lambda x: any(covers(p, x) for p in cover))
    errs = [x for x in inputs if cov(x) != (T[x] == 1)]
    if not errs:
        print(f"step {step}: COLLAPSE (a 1-term DNF computes SAT_n)")
        break
    print(f"step {step}: |A|={len(A)} onA={len(onA)} offA={len(offA)} pats={len(pats)} "
          f"cover={'ALL' if cover is True else len(cover)} errs={len(errs)} errs[0]={errs[0]}")
    A.append(errs[0])
