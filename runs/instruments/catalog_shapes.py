"""THE POINT-FORMS' CATALOG (the construction-rule's raw material, run 203).
Every extracted antichecker point, tagged by formula-shape: the parse-tree's structure
(the canonical shape-string), the negation-depth, the connective count. Then per rung: the
NEW shapes (the shapes not present at the previous rung) - the pattern-hunt over the
structures rather than the bit-strings."""
import sys
NN = int(sys.argv[1]) if len(sys.argv) > 1 else 8
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 5

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

def shape_of(tree):
    """the canonical shape-string of a parse-tree: the structure with the leaves collapsed."""
    if tree is None:
        return 'FAIL'
    k = tree[0]
    if k == 'var':
        return 'V'
    if k == 'false':
        return 'F'
    if k == 'not':
        return 'N(' + shape_of(tree[1]) + ')'
    if k == 'and':
        return 'A(' + shape_of(tree[1]) + ',' + shape_of(tree[2]) + ')'
    if k == 'or':
        return 'O(' + shape_of(tree[1]) + ',' + shape_of(tree[2]) + ')'
    return '?'

def neg_depth(tree):
    if tree is None:
        return 0
    k = tree[0]
    if k == 'not':
        return 1 + neg_depth(tree[1])
    if k in ('and', 'or'):
        return max(neg_depth(tree[1]), neg_depth(tree[2]))
    return 0

def conn_count(tree):
    if tree is None:
        return 0
    k = tree[0]
    if k == 'not':
        return 1 + conn_count(tree[1])
    if k in ('and', 'or'):
        return 1 + conn_count(tree[1]) + conn_count(tree[2])
    return 0

def label(tree):
    if tree is None:
        return 'FAIL'
    return 'ON' if satisfiable(tree) else 'OFF'

# the ladder's sets: re-run the greedy per-s and catalog the shapes
n = NN
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)

import itertools
def admissible(off_pts):
    return [''.join(p) for p in itertools.product('*01', repeat=n)
            if not any(covers(p, o) for o in off_pts)]

print("=== the n=8 catalog: per rung, the NEW shapes ===")
prev_shapes = set()
for s in range(1, SMAX + 1):
    A = []
    verdict = None
    for step in range(100):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            A.append([x for x in inputs if T[x] == 1][0]); continue
        pats = admissible(off_pts)
        # the LP-free cover-check at s (the small: the exhaustive over the admissible)
        cover = None
        # the greedy's cover via the MILP is overkill at n=8 s<=5: the simple backtracking
        def fc(rem, chosen):
            if not rem: return list(chosen)
            if len(chosen) >= s: return None
            x = rem[0]
            if any(covers(p, x) for p in chosen):
                return fc([y for y in rem if not any(covers(p, y) for p in chosen)], chosen)
            for p in pats:
                if covers(p, x):
                    r = fc([y for y in rem if not covers(p, y)], chosen + [p])
                    if r is not None: return r
            return None
        cover = fc(on_pts, [])
        if cover is None:
            verdict = 'WITNESS'; break
        errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
        if not errs:
            verdict = 'COLLAPSE'; break
        A.append(errs[0])
    shapes = {}
    for x in A:
        t = parse_prefix(x)
        sh = shape_of(t)
        shapes.setdefault(sh, []).append((x, label(t), neg_depth(t), conn_count(t)))
    new_shapes = [sh for sh in shapes if sh not in prev_shapes]
    print(f"rung s={s}: A size {len(A)} | verdict {verdict} | distinct shapes {len(shapes)} | NEW shapes {len(new_shapes)}")
    for sh in new_shapes:
        ex = shapes[sh][0]
        print(f"   NEW {sh}  (e.g. {ex[0]} {ex[1]}, negdepth {ex[2]}, conns {ex[3]})")
    prev_shapes = prev_shapes | set(shapes)
