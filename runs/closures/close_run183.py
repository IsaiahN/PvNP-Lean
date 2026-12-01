from pathlib import Path

Q = chr(34)
NL = chr(10)

# ---------- ledger row ----------
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a minimum-randomness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

row = ('Lean receipt layer originals (this record run 183 local build per user directive: make Lean 4 artefacts so '
       'held atoms get ground certification; package LeanReceipts pure Lean core no Mathlib Lean 4.36.0; the toy '
       'encoding formalized Form parseLenF fuel recursion evalF satF bitsOf; a bug chain found and fixed: parseLen '
       'initially failed STRUCTURAL recursion on List.drop k - Lean fell back to well founded recursion carrying '
       'sorryAx which BLOCKS kernel reduction and was the real reason rfl failed everywhere downstream, fixed by '
       'explicit fuel recursion; two receipts kernel-certified: sat7_is_3termDNF the COLLAPSE receipt at n=7 (the '
       '3-term DNF 01***** 100**** 10*001* computes SAT_7 on all 128 inputs) and antichecker8 the WITNESS receipt '
       'at n=8 (A8 = 01000000 UNSAT 00000000 SAT 10000000 - every 1-term DNF errs on some point, geometric proof: '
       'any subcube covering both ON points leaves bit 1 free and swallows the OFF point) checked by reduction over '
       'all 3^8 = 6561 subcube patterns; axiom footprint propext only; dual grounds agree Python brute force and '
       'the Lean kernel)',
       'the pipeline steps 2-3 (formalize, certify) now exist for OUR lineage: every future recursion round '
       'ground-checks exactly (kernel) instead of by script; the receipts provenance upgraded from script to kernel '
       'with two independent grounds agreeing; reversers kernel-certified toy read as P vs NP progress, native '
       'decide ofReduceBool avoided (stays on standard axioms), fuel insufficiency would surface as rfl failure '
       'itself a check',
       'kernel-certified TOY receipts only; no explicit NP-verifiable A over SAT truth tables for general circuits; '
       'no ell-gap; no Boolean crossing',
       'a lean-receipt result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation')

for f in row:
    assert Q not in f and chr(39) not in f
line = '    [' + ','.join(Q + f + Q for f in row) + ']'
s = s[:ins] + ',' + NL + line + s[ins:]
p.write_text(s, encoding='utf-8')
print('html row inserted: 1')

# ---------- svg footer ----------
svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'and the deterministic endpoint of protocol soundness is exactly NP=coNP (Goldwasser-Sipser verbatim); conditional A only under NC1/feasible anticheckers (arXiv 1706.04582'
new = ('and the deterministic endpoint of protocol soundness is exactly NP=coNP (Goldwasser-Sipser verbatim); '
       '+ run 183 the LEAN RECEIPT LAYER (user directive): our own kernel now certifies the held atoms - sat7_is_3termDNF '
       '(COLLAPSE receipt n=7, 3-term DNF on all 128 inputs) and antichecker8 (WITNESS receipt n=8, 3-point antichecker '
       'vs all 6561 1-term DNFs), axiom footprint propext only, dual grounds agree (Python brute force + Lean kernel); '
       'the pipeline formalize-certify now runs on our lineage; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582')
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

# ---------- census ----------
census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 183: the Lean receipt layer (heartbeat, 30 Nov 2026)
 - Built: LeanReceipts (pure Lean core, 4.36.0) - the toy encoding formalized; two receipts kernel-certified:
   sat7_is_3termDNF (COLLAPSE at n=7) and antichecker8 (WITNESS at n=8, 3 points vs all 6561 subcubes);
   axioms: propext only. Bug chain fixed: parseLen's List.drop recursion fell back to well-founded
   recursion with sorryAx - the real reason kernel reduction failed; fixed by explicit fuel recursion.
 - Scope: kernel-certified TOY receipts; not a P vs NP receipt; the four premises stay priced.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

# ---------- transfer record ----------
record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 183 CLOSED - the Lean receipt layer (user directive executed):
  - BUILT AND PASSING: the package LeanReceipts (pure Lean core, Lean 4.36.0, no Mathlib) formalizes the toy
    encoding (Form, parseLenF with explicit fuel, evalF, satF, bitsOf) and certifies TWO receipts by kernel
    reduction: sat7_is_3termDNF (the 3-term DNF 01*****/100****/10*001* computes SAT_7 on all 128 inputs - the
    COLLAPSE receipt at n=7) and antichecker8 (A8 = {01000000 SAT, 00000000 UNSAT, 10000000 SAT} errs on every
    1-term DNF over all 3^8 = 6561 subcube patterns - the WITNESS receipt at n=8; geometric proof: any subcube
    covering both ON points leaves bit 1 free and swallows the OFF point).
  - AXIOM FOOTPRINT: propext only (a standard axiom) on both theorems.
  - BUG CHAIN FOUND AND FIXED (counting toward the record's integrity ledger): parseLen originally failed STRUCTURAL
    recursion (List.drop k eliminated the possibility) and Lean's well-founded fallback carried sorryAx - which
    BLOCKS kernel reduction and was the real reason every rfl failed downstream; fixed by explicit-fuel structural
    recursion (fuel = input length suffices: every nested parse consumes at least two bits). The fuel sufficiency is
    itself checkable: if fuel were insufficient the finite-agreement rfl would fail - the check is the check.
  - MEANING IN THE RECURSION: the pipeline steps 2-3 (formalize, certify) now run on OUR lineage: every future
    round's ground-check is kernel-exact instead of script-based; the held atoms carry DUAL independent grounds
    (Python brute force and the Lean kernel) agreeing.
  - SCOPE (HARD RULE): kernel-certified TOY receipts - fixed small n, explicit objects. NOT a P vs NP receipt; the
    four premises remain frontier-priced. No Boolean crossing. Circle unchanged: one composition, eight rules,
    four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
