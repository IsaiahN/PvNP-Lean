from pathlib import Path

Q = chr(34)
NL = chr(10)

# ---------- 1. the LeanReceipts/README.md: the receipts 9-11 + the scan ----------
p = Path('LeanReceipts/README.md')
s = p.read_text(encoding='utf-8')
old_tail = """8. `receipt_rung3` — **WITNESS at n=8, rung three**: no 3-term DNF is correct on the 6-point
   set A6 (= A5 plus a3 = '10101000'; the SAME two OFF points). The dual certificate: M = 1
   over all 6,113 admissible subcubes, total mass 4 > 3; the 4-points/3-cubes pigeonhole.
   The extraction: the deterministic restart-0 greedy at s=3 (the 5-point predecessor still
   admitted the 3-cover ['01******', '100*****', '101001**'] - a3 breaks it).
   Kernel-certified, axioms [propext, Quot.sound]."""
new_tail = old_tail + """
9. `receipt_rung4` — **WITNESS at n=8, rung four**: no 4-term DNF is correct on the 10-point
   set A7 (5 pairwise OFF-separated ON points + the 5 OFF points their geometry routes to).
   The LP/MILP pipeline's first receipt: the fractional-packing LP certified nu* = 5 > 4 with
   integral dual weights; the Lean proof: ten pairwise geometry lemmas via geo_gen plus the
   generated 5-points/4-cubes pigeonhole. Kernel-certified, axioms [propext, Quot.sound].
10. `receipt_rung5` — **WITNESS at n=8, rung five**: no 5-term DNF is correct on the 10-point
   set Cert5 (6 pairwise OFF-separated ON points + 4 OFF points). nu* = 6 > 5, integral
   weights; the generated 6-points/5-cubes pigeonhole. Kernel-certified, axioms
   [propext, Quot.sound].
11. `receipt_collapse8` — **COLLAPSE at n=8 (the ceiling)**: SAT_8 has a 6-term DNF, correct
   on all 256 inputs. With receipt_rung5: the minimum DNF size for SAT_8 is EXACTLY 6 - the
   fixed-n ladder terminates, as the per-k trichotomy predicts. Kernel-certified, axioms
   [propext] alone - the purest receipt in the artifact.
12. `receipt_scan_rung12w` — **the weighted scan (n=10, s=12)**: the complete weighted scan
   over all 2^16 = 65,536 pattern slots (covering all 59,049 distinct n=10 patterns). The
   fractional regime's first Lean-certified component: the dyadic dual weights (0, 1/2, 1)
   scaled by 2 to integers; 18 weighted ON points carry total 25; every admissible subcube
   carries at most 2 (max load exactly 2, zero violations at the Python ground). The 12-cube
   assembly (the patOf-surjectivity + the union-bound) is in progress.
   Kernel-certified, axioms [propext] alone."""
assert old_tail in s, 'readme tail'
s = s.replace(old_tail, new_tail)
p.write_text(s, encoding='utf-8')
print('LeanReceipts/README updated')

# ---------- 2. the literature_graph's ledger row (the runs 195-197) ----------
p2 = Path('literature_graph.html')
s2 = p2.read_text(encoding='utf-8')
sep = 'a fractional-dual or growing-n result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s2.rfind(sep)
assert idx > 0, 'anchor'
ins = idx + len(sep) + 2
assert s2[ins-2:ins] == Q + ']', repr(s2[ins-2:ins])

row = ('THE s=12 WEIGHTED CERTIFICATE EXTRACTED AND THE WEIGHTED SCAN KERNEL-CERTIFIED (runs 195-197): the s=12 '
       'packing LP at the 90-point greedy set returns nu* = 12.5 with DYADIC dual weights (0, 1/2, 1) - scaled by '
       'the LCM 2 to integers: 18 points carry non-zero weight (7 twos + 11 ones), total 25. THE COMPLETE SCAN: '
       '44,477 admissible subcubes (avoiding the 33 OFF points), max load exactly 2, ZERO violations. THE MASS '
       'ARGUMENT: 12 cubes x max-load 2 = 24 < 25 => no 12-term DNF correct on the 51-point certificate subset. '
       'receipt_scan_rung12w: the complete weighted scan over all 2^16 = 65,536 pattern slots (covering all 59,049 '
       'distinct n=10 patterns) kernel-certified by the term-mode rfl reduction (the 358s build), axioms [propext] '
       'ALONE. THE ASSEMBLY LEMMAS: patOf_10_surj (every 10-length Lit-list is a scanned pattern - the '
       'length-parameterized induction + the omega-backed digit lemmas), allW12_cover (the scan coverage: the '
       'fuel-induction + the binary-tree halves), termSat_len_ne (the Ne-form). The remaining: the term-load-bound, '
       'the union-bound (the fold-pointwise chain), the covered = 25, the receipt assembly',
       'the n=10 WITNESS side at the top rung is in the Lean endgame: the scan certified, the assembly lemma-list '
       'enumerated with the exact error-shapes; the fractional regime needs the weighted scan (the integral '
       '(s+1)-separated pattern broke at s=12); reversers: toy-n is not asymptotic evidence, DNF is not general '
       'circuits, the finite scans are not inductive proofs over all s',
       'Python-ground + kernel TOY receipt (the weighted scan, n=10 s=12); no explicit NP-verifiable A over SAT '
       'for general circuits; no ell-gap; no Boolean crossing',
       'a full-s12-witness or growing-n result yielding an explicit NP-verifiable A over SAT or a receipted '
       'Boolean separation')
for f in row:
    assert Q not in f and chr(39) not in f
line = '    [' + ','.join(Q + f + Q for f in row) + ']'
s2 = s2[:ins] + ',' + NL + line + s2[ins:]
p2.write_text(s2, encoding='utf-8')
print('ledger row inserted')

# ---------- 3. the main README's touched bits ----------
p3 = Path('PvNP-Lean/README.md')
s3 = p3.read_text(encoding='utf-8')
old_last = 'Last updated: 1 Dec 2026 (run 192 closed: the n=8 ladder COMPLETE - the ceiling certified, min DNF exactly 6)'
new_last = 'Last updated: 1 Dec 2026 (runs 195-197: the s=12 weighted certificate extracted; the weighted scan kernel-certified; the assembly in the Lean endgame)'
if old_last in s3:
    s3 = s3.replace(old_last, new_last)
    p3.write_text(s3, encoding='utf-8')
    print('README stamp updated')
else:
    print('README stamp: pattern differs, skipped')
