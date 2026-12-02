"""Verify the bug: (1) the hand-built 4-term DNF is correct on A7 (the greedy's WITNESS
verdict at rung 4 is false); (2) which ON pair is co-coverable (the M=2 witness);
(3) demonstrate max_patterns_avoiding's restricted enumeration misses *1******."""
src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 8
A7 = ['01000000', '00000000', '10000000', '10100000', '10100100', '10101000', '10101001', '11100010']
labels = [1, 0, 1, 0, 1, 1, 0, 1]
T7 = dict(zip(A7, labels))

dnf4 = ['*1******', '10000000', '10100100', '10101000']
ok = all(any(covers(p, x) for p in dnf4) == (T7[x] == 1) for x in A7)
print("the hand-built 4-term DNF correct on A7:", ok)
for x in A7:
    cov = [p for p in dnf4 if covers(p, x)]
    print(" ", x, "label", T7[x], "covered by", cov)

# which ON pair is co-coverable?
on_pts = [x for x in A7 if T7[x] == 1]
off_pts = [x for x in A7 if T7[x] == 0]
import itertools
for (x, y) in itertools.combinations(on_pts, 2):
    found = None
    for m in range(3 ** n):
        pat = []
        v = m
        for _ in range(n):
            pat.append('*01'[v % 3]); v //= 3
        if any(covers(pat, o) for o in off_pts):
            continue
        if covers(pat, x) and covers(pat, y):
            found = ''.join(pat); break
    if found:
        print("co-coverable ON pair:", (x, y), "by", found)

# the restricted enumeration misses *1******?
pats = set(max_patterns_avoiding(off_pts, n))
print("'*1******' in max_patterns_avoiding(off_pts):", '*1******' in pats)
print("restricted pats size:", len(pats))
allpat = [''.join(p) for p in itertools.product('*01', repeat=n) if not any(covers(p, o) for o in off_pts)]
print("complete admissible pats size:", len(allpat))
print("complete-enum finds the 4-cover:",
      find_cover([x for x in A7 if T7[x] == 1], allpat, 4) is not None)
