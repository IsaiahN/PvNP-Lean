from pathlib import Path

# consolidate the verified scratch lemmas into Rung12w.lean
scratch = Path('LeanReceipts/LeanReceipts/ScratchS.lean').read_text(encoding='utf-8')
# strip the import line and keep the proven content
lines = scratch.split('\n')
body = '\n'.join(l for l in lines if not l.startswith('import '))
# drop the digit_* helper lemmas (they are internal to the surjectivity proof - keep them, harmless)
rung = Path('LeanReceipts/LeanReceipts/Rung12w.lean')
s = rung.read_text(encoding='utf-8')
if 'patOf_10_surj' in s:
    print('already consolidated')
else:
    s = s + '\n' + body + '\n'
    rung.write_text(s, encoding='utf-8')
    print('consolidated into Rung12w.lean')

# the record stamp
rec = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = rec.read_text(encoding='utf-8')
r += """

RUN 197 PARTIAL - THE s=12 ASSEMBLY'S SUPPORTING LEMMAS VERIFIED (the scratch):
 - patOf_10_surj: every 10-length Lit-list is patOf 10 m for some m - the length-parameterized
   induction (the per-digit mod/div lemmas digit_mod/digit_div by omega; the digit-cases by the
   rw-chains + the litOf evaluation; the +0-normalization note: the zero-case's m is 3*m2 + 0,
   normalized to 3*m2 by simp). THE KEY LEMMA connecting the arbitrary DNF terms to the scanned
   patterns.
 - allW12_cover: allW12 fuel lo = true -> every j in [lo, lo + 2^fuel) has wCheck12 j = true -
   the fuel-induction with the binary-tree halves (Bool.and_eq_true_iff + the omega-split).
 - termSat_len_ne: the length-mismatched term covers nothing (the load-0 case's groundwork).
 - THE REMAINING for the full s=12 WITNESS receipt: the term-load-bound (the admissible term ->
   load <= 2 via the surjectivity + the scan-cover + the decide-extraction), the union-bound
   (the covered <= the sum of the loads - the fold-pointwise-monotone lemma), the covered = 25
   (the coverage at the 18 weighted points), and the assembly (25 <= 24 -> False).
 - No P vs NP claim.
"""
rec.write_text(r, encoding='utf-8')
print('record stamped (run 197 partial)')
