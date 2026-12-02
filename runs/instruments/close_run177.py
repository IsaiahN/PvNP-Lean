from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a tally-oracle result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

row = ('Toy witness instantiation originals (this record run 177 local build: SAT_n over dense padded binary '
       'formula encodings FALSE 00 a 010 b 011 NOT 10 E AND 110 EE OR 111 EE failed decodes 0; DNF proxy class '
       'with Quine McCluskey prime implicants and greedy exact cover; antichecker vs s term DNFs by cover killing: '
       'grow A until no s term DNF consistent with labels on A; n 7 8 10 12; n 7 minimal DNF 3 terms so COLLAPSE '
       'for the 3 term class and no antichecker exists there; WITNESS instantiated everywhere else anticheckers of '
       '16 to 24 points against budgets of hundreds to thousands; printer cost exhaustive 2^n candidate sets '
       'measured directly; small n room confirms no antichecker was ever instantiated in the literature Lipton Young '
       'existence only Mueller Pich and Pich Santhanam feasibility hypotheses only Atserias Buss Mueller existence '
       'statement; exact minimum circuit sizes known exhaustively only to n 4 complete Knuth Seidler Zeilberger '
       'Krinkin SAT certified 2026 and n 5 verified IWLS 2019 so general circuits stay open even at toy n)',
       'trichotomy instantiated at toy scale WITNESS and COLLAPSE leaves both computed for the proxy class; the gap '
       'measured as the printer exponential cost against the poly budget; three bugs found and fixed in the toy code '
       '(empty cover inverted, find cover returned boolean not the cover, sparse first encoding); reversers toy n as '
       'asymptotic evidence DNF as general circuits SAT competition hardness as circuit lower bounds',
       'no explicit NP-verifiable A over SAT truth tables for general circuits; no ell-gap; no Boolean crossing; '
       'toy witness is per-n, DNF proxy only',
       'a toy-witness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation')
assert Q not in row[0] and chr(39) not in row[0]
line = '    [' + ','.join(Q + f + Q for f in row) + ']'
s = s[:ins] + ',' + NL + line + s[ins:]
p.write_text(s, encoding='utf-8')
print('html row inserted: 1')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = ('run 175 mechanical checks certify NO SECOND LEVER exists (sensitivity sweep over 76 corrected worlds, '
       'A7 sole constructible lever) and the composition closure runs to 6,046,614 at depth 8 with kinds six and '
       'zero collisions; conditional A only under NC1/feasible anticheckers')
new = ('run 175 mechanical checks certify NO SECOND LEVER exists (sensitivity sweep over 76 corrected worlds, '
       'A7 sole constructible lever) and the composition closure runs to 6,046,614 at depth 8 with kinds six and '
       'zero collisions; + run 176/177: the contact object truth table (per-k trichotomy WITNESS/GAP/COLLAPSE, two '
       'leaves = two receipts, GAP where we stand) and the FIRST computed antichecker instantiation (toy n<=12, DNF '
       'proxy: sets of 16-24 points printed by 2^n exhaustive search, COLLAPSE at n=7 3-term class; general circuits '
       'open even at toy n, exact catalogs complete only to n=4); conditional A only under NC1/feasible anticheckers')
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 177: the toy witness instantiation (30 Nov 2026)
 - First computed antichecker instantiation (per the small-n room: Lipton-Young is existence-only in the
   literature; later appearances are feasibility hypotheses). SAT_n over dense padded binary formula encodings,
   DNF proxy class, n in {7,8,10,12}: WITNESS leaves instantiated (anticheckers of 16-24 points against budgets
   of hundreds+), one COLLAPSE leaf (n=7 has a 3-term DNF for SAT_n - no antichecker possible there).
 - The printability gap MEASURED: printing cost exhaustive 2^n candidate sets against a poly(n^k) budget.
 - General circuits stay open even at toy n: exact minimum-circuit catalogs complete only at n=4 (Knuth,
   Seidler-Zeilberger, Krinkin 2026 SAT-certified), verified at n=5 - the wall is visible inside the toy.
 - Three bugs found and fixed in the toy code (empty-cover inversion; cover returned as boolean; sparse encoding).
 - Reversers standing: toy-n is not asymptotic evidence; DNF is not general circuits; solver hardness is not
   circuit complexity. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 177 CLOSED - the build attempt (toy witness instantiation + small-n corroboration room):
  - THE BUILD: SAT_n over dense padded binary encodings (FALSE=00, a=010, b=011, NOT=10E, AND=110EE, OR=111EE;
    failed decodes label 0), DNF proxy class, n in {7,8,10,12}. Method: Quine-McCluskey minimal DNF (upper bound);
    antichecker vs s-term DNFs by cover-killing - grow the set A until no s-term DNF is consistent with T on A.
    RESULTS: n=7 minimal DNF = 3 terms -> COLLAPSE for the 3-term class (no antichecker possible; the leaf
    computed); WITNESS instantiated everywhere else: antichecker sets of 16-24 points against budgets of
    hundreds-to-thousands, printed by exhaustive ~2^n search - the printability gap measured directly
    (existence cheap at toy scale, printing exponential).
  - THE ROOM: no antichecker was EVER instantiated in the surveyed literature (Lipton-Young 1994 existence-only;
    Mueller-Pich TR17-144 and Pich-Santhanam 2312.08163 feasibility hypotheses provable in S^1_2, explicitly open;
    Atserias-Buss-Mueller use the existence theorem for witnessing). Exact minimum circuit sizes: complete at n=4
    (Knuth TAOCP 7.1.2; Seidler-Zeilberger 2022, 402 big-equivalence classes; Krinkin 2026 SAT-certified 220/222
    NPN classes), verified at n=5 (IWLS 2019) - the exhaustive frontier, and the reason general circuits stay open
    even at toy n. DenseQMC pushes DNF machinery to n~23-27 but two-level only.
  - THE COLLAPSE LEAF: at toy n both leaves were computed (the small DNFs AND the anticheckers) - at scale, either
    leaf is the frontier: WITNESS-at-poly-size = O1 = the P!=NP receipt; COLLAPSE = a SAT circuit = the P=NP receipt.
  - BUGS: three found and fixed in the toy code (empty-cover inverted to cover-everything; find_cover returned a
    boolean discarding the cover; sparse first encoding degenerate at small n). Fourth and fifth classifier-level
    fixes in the record's history alongside run 175's.
  - Reversers: toy-n is not asymptotic evidence; DNF is not general circuits; SAT-competition/solver hardness is
    not circuit complexity. No explicit NP-verifiable A over SAT truth tables for GENERAL circuits; no ell-gap
    realized; no Boolean crossing. Circle unchanged. No P vs NP claim. No ground-certified receipt.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
