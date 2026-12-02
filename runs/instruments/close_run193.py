from pathlib import Path

Q = chr(34)
NL = chr(10)

# ---------- 1. the census addendum (the runs 190-192) ----------
cen = Path('THEOREM_CLASS_CENSUS.md')
t = cen.read_text(encoding='utf-8')
t += """

## Automation runs 190-192: rung four proven, rung five proven, the n=8 ceiling certified (30 Nov - 1 Dec 2026)
 - Bug 7 (found, fixed, retracted): max_patterns_avoiding's leftmost-star-first recursion
   enumerated only prefix-ordered patterns (16 of 5,921 admissible at n=8 with 3 off points),
   producing a false WITNESS verdict at rung 4. The hand-verified 4-term DNF
   [*1******, 10000000, 10100100, 10101000] is correct on the premature 8-point set. Rungs 1-3
   receipts unaffected (complete-scan certificates). Fixed to the complete 3^n enumeration.
 - THE LP/MILP PIVOT: the brute backtracking was killed at 44 CPU-minutes; replaced by the
   fractional-packing LP (max sum(w) s.t. every admissible cube carries weight <= 1) - nu* > s
   certifies WITNESS by weak duality AND yields the dual weight vector in one solve; the
   integer-cover MILP handles the continue-case. scipy HiGHS.
 - RUNG FOUR PROVEN (Rung4.lean): receipt_rung4, axioms [propext, Quot.sound]. The 10-point
   certificate subset (5 pairwise OFF-separated ON points + 5 OFF points); nu* = 5 > 4 with
   integral weights; the generated 5-points/4-cubes pigeonhole.
 - RUNG FIVE PROVEN (Rung5.lean): receipt_rung5, axioms [propext, Quot.sound]. The 10-point
   certificate subset (6 pairwise OFF-separated ON points + 4 OFF points); nu* = 6 > 5. The
   rung-5 separated set is NOT nested in rung 4's - the invariant is the packing number
   alpha >= s+1 of the co-coverability hypergraph.
 - THE MOVE-2 SEQUENCE: 3, 4, 5, 6 - the dual weights integral at every rung; the certificate
   at rung s is (s+1) mutually OFF-separated ON points.
 - THE n=8 CEILING (Rung6.lean): the greedy at s=6 rebuilt the 32-point set and the MILP found
   a 6-term DNF correct on ALL 256 inputs ([01******, 1*101000, 10*001**, 100*****, 1110001*,
   11101*00]). receipt_collapse8, axioms [propext] alone. WITH receipt_rung5: the minimum DNF
   size for SAT_8 is EXACTLY 6 - the fixed-n ladder terminates from both sides, as the
   certified per-k trichotomy predicted.
 - THE LADDER STATE: n=8 COMPLETE (WITNESS s=1..5, COLLAPSE s=6); the n=10 window next (the
   min DNF there is 13); the general-s program's Move-3 induction candidate: the separated-
   packing number grows by at least one per rung.
Circle unchanged.
"""
cen.write_text(t, encoding='utf-8')
print('census appended')

# ---------- 2. the HTML ledger row (the runs 190-192) ----------
p = Path('literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a rung3-dual result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

row = ('Rung four and rung five KERNEL-CERTIFIED and the n=8 CEILING CERTIFIED FROM BOTH SIDES (runs 190-192: '
       'receipt_rung4, receipt_rung5, receipt_collapse8 - the axiom profiles [propext, Quot.sound] and [propext] '
       'alone). Bug 7 found and fixed (the pattern-enumeration helper emitted 16 of 5,921 admissible patterns, '
       'producing a false WITNESS verdict; the rung 1-3 receipts unaffected). THE LP/MILP PIVOT: the '
       'fractional-packing LP certifies WITNESS by weak duality (nu* > s) AND yields the dual weight vector in one '
       'solve. THE MOVE-2 SEQUENCE: 3, 4, 5, 6 - the dual weights integral at every rung; the certificate at rung s '
       'is (s+1) mutually OFF-separated ON points; the separated sets are NOT nested - the invariant is the packing '
       'number alpha >= s+1. THE n=8 CEILING: the MILP found a 6-term DNF correct on all 256 inputs; with the '
       'rung-five receipt the minimum DNF size for SAT_8 is EXACTLY 6 - the fixed-n ladder terminates from both '
       'sides, exactly as the certified per-k trichotomy predicted',
       'the per-k trichotomy INSTANTIATED at n=8: WITNESS receipts at s=1..5 (the 3, 5, 6, and 10-point '
       'antichecker sets), COLLAPSE at s=6 - the measurement window closes with both leaves certified; the '
       'general-s program moves to growing n (the n=10 window: the min DNF there is 13); reversers: toy-n is not '
       'asymptotic evidence, DNF is not general circuits, the finite scans are not inductive proofs over all s',
       'Python-ground + kernel TOY receipts (DNF proxy s in 1..6, n=8 complete column); no explicit NP-verifiable '
       'A over SAT for general circuits; no ell-gap; no Boolean crossing',
       'an n=10-ladder result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation')

for f in row:
    assert Q not in f and chr(39) not in f
line = '    [' + ','.join(Q + f + Q for f in row) + ']'
s = s[:ins] + ',' + NL + line + s[ins:]
p.write_text(s, encoding='utf-8')
print('html row inserted')

# ---------- 3. the SVG footer (text-only extension) ----------
svg = Path('problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'LADDER: rungs 1-3 PROVEN (kernel; A5 vs 2-term, A6 vs 3-term; the M=1 dual measure); rung 4 next; the top rung frontier-priced.'
new = ('LADDER: n=8 COMPLETE (rungs 1-5 PROVEN kernel; COLLAPSE at 6 - min DNF exactly 6, both sides certified); '
       'the n=10 window next; the top rung frontier-priced.')
assert old in v, 'svg footer ladder line not found'
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')
print('svg footer extended')
