from pathlib import Path

# rung_n12.py: the MILP's sparse-A orientation (the (k-constraints, m-vars) = the transpose)
# + the fast incidence-build (the stars' product, not the 1e9 cover-checks)
p = Path('rung_n12.py')
s = p.read_text(encoding='utf-8')

old_build = """def build_sparse(on_pts, pats):
    \"\"\"the sparse incidence: rows = patterns, cols = ON points.\"\"\"
    rows, cols = [], []
    for j, p in enumerate(pats):
        for i, x in enumerate(on_pts):
            if covers(p, x):
                rows.append(j); cols.append(i)
    data = np.ones(len(rows), dtype=float)
    return sp.csr_matrix((data, (rows, cols)), shape=(len(pats), len(on_pts)))"""
new_build = """on_index_cache = {}

def build_sparse(on_pts, pats):
    \"\"\"the sparse incidence: rows = patterns, cols = ON points.
    The fast form: per pattern, enumerate the stars' 0/1 fills (2^stars points covered);
    the total across all patterns is 3^n, so this is linear in the pattern count overall.\"\"\"
    on_index = {x: i for i, x in enumerate(on_pts)}
    rows, cols = [], []
    for j, p in enumerate(pats):
        stars = [i for i in range(n) if p[i] == '*']
        fixed = [(i, p[i]) for i in range(n) if p[i] != '*']
        for fill in itertools.product('01', repeat=len(stars)):
            bits = list(p)
            for pos, b in zip(stars, fill):
                bits[pos] = b
            i = on_index.get(''.join(bits))
            if i is not None:
                rows.append(j); cols.append(i)
    data = np.ones(len(rows), dtype=float)
    return sp.csr_matrix((data, (rows, cols)), shape=(len(pats), len(on_pts)))"""
assert old_build in s, 'build anchor'
s = s.replace(old_build, new_build)

old_milp = """    A = build_sparse(on_pts, pats)
    res = milp(c=np.ones(m),"""
new_milp = """    A_pt = build_sparse(on_pts, pats)
    A = A_pt.T.tocsr()
    res = milp(c=np.ones(m),"""
assert old_milp in s, 'milp anchor'
s = s.replace(old_milp, new_milp)

p.write_text(s, encoding='utf-8')
print('rung_n12.py fixed: the fast build + the MILP transpose')
