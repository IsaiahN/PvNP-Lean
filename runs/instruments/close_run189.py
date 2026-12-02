from pathlib import Path

Q = chr(34)
NL = chr(10)

# ---------- 1. the record: RUN 189 ----------
rec = Path('TETHER_VPVNP_TRANSFER_RECORD.md')
c = rec.read_text(encoding='utf-8')
c += """

RUN 189 CLOSE - RUNG THREE EXTRACTED AND KERNEL-CERTIFIED (the same run):
 - THE PYTHON GROUND: the deterministic restart-0 greedy (the errs[0] rule) at s=3, n=8:
   the 6-point antichecker A6 = A5 plus a3 = '10101000' (4 ON: a, NOT-FALSE, a2, a3; the
   SAME two OFF points: FALSE, OFF2). Verdict WITNESS at 6 points - the plan's 24-point
   estimate superseded by a smaller, stronger set. Coherence: the 5-point predecessor still
   admitted the 3-cover ['01******', '100*****', '101001**'] (rung two's set is correctly
   killed by rung three's budget); the a3 point breaks it.
 - THE DUAL CERTIFICATE (the complete scan): M = 1 over ALL 3^8 = 6,561 subcubes (6,113
   admissible - avoiding the two OFF points): every admissible subcube covers at most ONE ON
   point; the total mass 4 > 3*M = 3 - no 3-cover by weak duality. The direct check: no 3
   admissible cubes cover the 4 ON points (find_cover None; the brute trio-scan over the
   admissible patterns: none). WLOG completeness: a correct 3-term DNF's every term avoids
   every OFF point (else it errs there), so the admissible restriction loses nothing.
 - THE LEAN PROOF (Rung3.lean, the rung-two machinery REUSED verbatim): the three NEW
   pairwise geometry lemmas (geo_a_a3 -> FALSE; geo_nf_a3, geo_a2_a3 -> OFF2) via geo_gen +
   Pointwise3 (imported from Rung2.lean); a6 membership facts; dnf_split3 (the three-cube
   cover-disjunction, the two-case Bool pattern, no symbolic beq); false3_err/off23_err;
   the GENERATED pigeonhole tree (4 ON points in 3 cubes - every assignment hits a shared
   cube before the fourth assignment completes; the tree emitted programmatically by
   gen_rung3.py). receipt_rung3 : ReceiptRung3 - kernel-checked, axioms [propext,
   Quot.sound] (verified by CheckRung3.lean).
 - THE ARTIFACT: Statement.lean carries A6/Correct3/ReceiptRung3; Challenge.lean's frontier
   moved to rung four (the s=4 extraction); README.md carries receipts 7-8 (rungs two-three).
 - THE LADDER: rung 1 PROVEN (kernel, every n>=4); rung 2 PROVEN (kernel); rung 3 PROVEN
   (kernel); rung 4 next (the s=4 extraction at the Python ground); the top rung (the
   general-s step) priced at the frontier - the sharp-threshold fact stands: at polynomial
   size, witness = separation; the rungs do not stack into a P!=NP receipt.
 - No P vs NP claim. The four premises stay frontier-priced. Circle unchanged.
"""
rec.write_text(c, encoding='utf-8')
print('record: run 189 stamped')

# ---------- 2. the census ----------
cen = Path('THEOREM_CLASS_CENSUS.md')
t = cen.read_text(encoding='utf-8')
t += """

## Automation run 189: rungs two and three kernel-certified (30 Nov 2026)
 - Rung two PROVEN in Lean (Rung2.lean): receipt_rung2 : ReceiptRung2, axioms [propext,
   Quot.sound]. The machinery: Pointwise3 (the pointwise triple-relation inductive) +
   stepSat (the per-position fact) + geo_gen (one induction, no hypothesis threading) +
   the 8-case pigeonhole. The dual certificate: M=1, mass 3 > 2.
 - Rung three EXTRACTED (Python ground) and PROVEN in Lean (Rung3.lean): the 6-point set
   A6 = A5 + a3='10101000' vs ALL 3-term DNFs at n=8; M=1 over all 6,113 admissible
   subcubes, mass 4 > 3; the 4/3 pigeonhole generated programmatically. receipt_rung3,
   axioms [propext, Quot.sound]. The plan's 24-point estimate superseded (6 points suffice
   at the errs[0] rule). The 5-point predecessor still admits the 3-cover - the rungs are
   coherent (each set killed by the next budget).
 - The ladder: rungs 1-3 PROVEN; rung 4 next; the top rung priced at the frontier. The
   rungs do not stack into a Boolean receipt (the sharp-threshold fact stands).
Circle unchanged.
"""
cen.write_text(t, encoding='utf-8')
print('census appended')

# ---------- 3. the HTML ledger row ----------
p = Path('literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a rung2-dual result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

row = ('Rung two and rung three KERNEL-CERTIFIED (this record run 188/189: receipt_rung2 and receipt_rung3, '
       'both with axioms propext + Quot.sound - no sorryAx, no Classical.choice). Rung two: no 2-term DNF is '
       'correct on the 5-point antichecker A5 at n=8, proven by the dual certificate (the uniform measure on '
       'the 3 ON points: M=1, every subcube avoiding the two OFF points covers at most one ON point; the total '
       'mass 3 > 2 - no 2-cover by weak duality) via the Pointwise3/stepSat/geo_gen machinery (one induction, '
       'no hypothesis threading) plus the 8-case pigeonhole. Rung three: the Python extraction (the '
       'deterministic restart-0 greedy at s=3) found the 6-point set A6 = A5 + a3=10101000 (4 ON, the SAME two '
       'OFF points) - the plan 24-point estimate superseded; the complete 6,561-cube scan verifies M=1 (6,113 '
       'admissible subcubes), the mass 4 > 3, and no 3 admissible cubes cover the 4 ON points (the brute '
       'trio-scan); the Lean proof reuses geo_gen for the three new pairwise geometry lemmas plus the '
       'programmatically generated 4-points/3-cubes pigeonhole tree. Coherence: the 5-point predecessor still '
       'admits the 3-cover 01****** / 100***** / 101001** - each rung set is killed by the next rung budget',
       'the ladder rungs 1-3 PROVEN at the kernel (rungs 2-3 by the dual-measure method: the OFF points block '
       'every multi-ON subcube, so the mass argument does all the work); the top rung (the general-s step) '
       'priced at the frontier - the sharp-threshold fact stands: at polynomial size, witness = separation, '
       'the rungs do not stack; reversers: toy-n is not asymptotic evidence, DNF is not general circuits, a '
       'finite cube-scan is not an inductive proof over all s, the kernel receipt certifies the toy statement '
       'only',
       'Python-ground + kernel TOY receipts (DNF proxy s in 1..3, n=8); no explicit NP-verifiable A over SAT '
       'for general circuits; no ell-gap; no Boolean crossing',
       'a rung3-dual result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation')

for f in row:
    assert Q not in f and chr(39) not in f
line = '    [' + ','.join(Q + f + Q for f in row) + ']'
s = s[:ins] + ',' + NL + line + s[ins:]
p.write_text(s, encoding='utf-8')
print('html row inserted')

# ---------- 4. the SVG footer (text-only extension - no new elements) ----------
svg = Path('problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'rung 1 PROVEN rung 2 Python-certified rung 3 next; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582'
new = ('rung 1 PROVEN rung 2 KERNEL-CERTIFIED (receipt_rung2, propext+Quot.sound) rung 3 EXTRACTED+KERNEL-CERTIFIED '
       '(the 6-point A6 vs 3-term DNFs, M=1, mass 4>3, receipt_rung3) rung 4 next; conditional A only under '
       'NC1/feasible anticheckers (arXiv 1706.04582')
assert old in v, 'svg footer tail not found'
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')
print('svg footer extended')
