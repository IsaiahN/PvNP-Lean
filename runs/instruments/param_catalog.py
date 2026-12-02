from pathlib import Path

# the catalog's n-parameterization (the argv) + the n=10-launch
p = Path('catalog_shapes.py')
s = p.read_text(encoding='utf-8')
old = """src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

def shape_of(tree):"""
new = """import sys
NN = int(sys.argv[1]) if len(sys.argv) > 1 else 8
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 5

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

def shape_of(tree):"""
assert old in s, 'head anchor'
s = s.replace(old, new)

old2 = """# the n=8 ladder's sets: re-run the greedy per-s (fast) and catalog the shapes
n = 8"""
new2 = """# the ladder's sets: re-run the greedy per-s and catalog the shapes
n = NN"""
assert old2 in s, 'n anchor'
s = s.replace(old2, new2)

old3 = "for s in range(1, 6):"
new3 = "for s in range(1, SMAX + 1):"
assert old3 in s, 'range anchor'
s = s.replace(old3, new3)

# the fc-backtracking's exponential at the higher-s: bound it - the fallback to the MILP-style
# (keep the backtracking but the pats' cap: hmm - the pragmatic: the s<=6-scope at n=10)
p.write_text(s, encoding='utf-8')
print('catalog parameterized')
