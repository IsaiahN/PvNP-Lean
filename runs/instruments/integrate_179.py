from pathlib import Path

Q = chr(34)
NL = chr(10)

# ---------- 1. literature_graph.html: three rows ----------
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'an independence-frontier result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    (
        'Recursive cut of the held shape originals (this record run 179 local cut per user correction: recursively '
        'cut the shape of what we DO have until the receipt forms; Fig 13 :136 the question is not one question and '
        'must be split before it is searched again; depth 3 cut tree with every leaf classified HELD PRICED OPEN; '
        'P1 EF not p-bounded cut into NP not coNP implies EF not p bounded CHEAPEST EDGE downstream of the complement '
        'seal, Krajicek generator route priced, EF unprovability in PV1 priced; P2 S1_2 provability cut into circular '
        'presupposes O1 and APC1 feasible MinMax one notch too strong; P3 E hardness cut into explicitness chasm 4n '
        'frontier, natural property constructivity failing leg, algorithmic method ENP ceiling; P4 OWF cut into '
        'superset premise and unproven candidates; COLLAPSE leaf cut into algorithmic method one direction only plus '
        'toy DNF HELD; GAP state cut into calibration identity and sharp threshold; held atoms inventory toy '
        'anticheckers n at most 12, composition closure depth 8, 68 world model, truth table, the maps)',
        'every path bottoms at the same four frontier-priced premises no discounted premises confirmed at cut depth 3; '
        'the cut exposes an ORDER the cheapest entry into the print chain runs through NP not coNP which is the only '
        'open row with a proved seal one notch away and the missing step is quantitative not structural; receipts '
        'formed at toy scale from held atoms; recursion continues with the complement-seal cut on the time axis',
        'no explicit NP-verifiable A over SAT truth tables at full scale; no ell-gap; no Boolean crossing; '
        'the cut is bookkeeping not a receipt',
        'a recursive-cut result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'VP VNP artifact event originals (github anthropics formal-math commit 918c8e2 vp-vnp VP not VNP paper and '
        'Lean proof 333 files 73324 additions; discovered by an internal research Claude model paper and '
        'formalization written by AI models NO HUMAN MATHEMATICIAN HAS CHECKED THE PROOF per its own README; claims '
        'the permanent outside characteristic 2 and the Hamiltonian cycle polynomial need more than m to the c times '
        'log m to the one third gates over EVERY field including approximating circuits so VP is a proper subset of '
        'VNP and VNP is not contained in the closure of VP; the README itself states THIS DOES NOT SETTLE P VS NP; '
        'verification chain lake build + PrintAxioms standard axioms only + nanoda second kernel; Statement.lean read '
        'by this record and the definitions judged faithful Computes straight line programs perm generic permanent '
        'VP VPBar VNP standard Separation forall fields VP subset VNP; issue 63 independent bridge proving statement '
        'equivalence with a separate OpenAI formalization; kernel build launched by this record PENDING; '
        'DEPRIORITIZED by user correction: different problem - algebraic frame; prestige and Lean 4 are not '
        'relevance; do not wait on it)',
        'logged as an IMPORT EVENT in the algebraic frame pending kernel verification; NOT a Boolean receipt; '
        'no Boolean crossing is claimed by the artifact itself; method is lower bound machinery obstacle building '
        'and cannot produce circuits for the collapse leaf; if it transfers anywhere it speaks to the WITNESS leaf; '
        'reversers algebraic receipt read as Boolean receipt, AI written as verified, statement equivalence as proof check',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; algebraic event not a receipt here',
        'a vp-vnp-event result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Corrected configuration model originals (this record run 178 local: constraint a8 implies not a2 added - '
        'OWF existence implies P not NP; the run 175 model had A8 disconnected BY OMISSION a model bug; '
        'corrected-again space 68 of 256 consistent; the original 68 was right by coincidence of two cancelling '
        'errors spurious a2 implies a4 present and a8 implies not a2 absent; P NP worlds 8 was 16; levers A8 '
        'SUPERSET premise debited three ways, A7 sole ITEMIZED lever, A3 False open seal also forces NP not PSPACE, '
        'A1 False native form, A2 trivial; no pair or triple lever beyond singles)',
        'lever uniqueness survives the correction: A7 remains the only lever whose construction cost is itemized '
        '(the print chain); A8 joins as a lever but the debit eats the route; reversers model omissions left '
        'unconnected, coincidence of counts read as validation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; configuration bookkeeping',
        'a corrected-model result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
]

lines = []
for i, row in enumerate(rows):
    for f in row:
        assert Q not in f, 'quote in row %d' % i
        assert chr(39) not in f, 'apostrophe in row %d' % i
    line = '    [' + ','.join(Q + f + Q for f in row) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 3')

# ---------- 2. SVG footer ----------
svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = ("and independence has one live program (bounded arithmetic) with Shoenfield absoluteness blocking forcing; "
       "conditional A only under NC1/feasible anticheckers")
new = ("and independence has one live program (bounded arithmetic) with Shoenfield absoluteness blocking forcing; "
       "+ run 179 recursive cut of the held shape: every leaf classified HELD/PRICED/OPEN at depth 3, no discounted "
       "premises confirmed again, cheapest edge exposed (NP not coNP implies EF not p-bounded; the complement seal is "
       "the only open row with a proved seal one notch away - the missing step is quantitative), receipts form at toy "
       "scale from held atoms, next cut = the complement seal on the time axis; + model corrected again (a8 implies "
       "not a2: OWFs are a superset premise; 68/256; lever uniqueness survives with A7 sole itemized lever); "
       "+ vp-vnp artifact logged as an algebraic-frame import event, kernel pending, DEPRIORITIZED per user correction "
       "(different problem; no Boolean crossing claimed); conditional A only under NC1/feasible anticheckers")
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

# ---------- 3. census ----------
census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 179 + integration beat (30 Nov 2026)
 - Recursive cut (depth 3): every leaf HELD / PRICED / OPEN; bottoms at the same four frontier-priced premises;
   cheapest edge exposed: NP != coNP implies EF not p-bounded - the complement-seal route, the only open row with
   a proved seal one notch away (quantitative missing step). Receipts form at toy scale from held atoms; next cut
   = complement seal on the time axis.
 - Configuration model corrected again: a8 => not a2 wired in (OWFs are a superset premise); 68/256; P=NP worlds 8;
   lever uniqueness survives (A7 sole itemized lever; A8 lever but debit eats the route).
 - vp-vnp artifact logged as an algebraic-frame import event (kernel pending, DEPRIORITIZED per user correction -
   different problem; no Boolean crossing claimed by the artifact itself).
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

# ---------- 4. panel 1e of p_np_venn.html: cheapest-edge line ----------
venn = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
w = venn.read_text(encoding='utf-8')
anchor = 'THREE LINES OF WORK REMAIN: (1) artefact work = the proof itself; (2) quantitative work on the log-space complement seal; (3) cross-state work on P=PSPACE.'
i2 = w.find(anchor)
assert i2 > 0
line_end = w.find('/>', i2)
ins2 = line_end + 2
add = ('      <text x="40" y="802" fill="#ffb0b0" font-size="10.5">RECURSIVE CUT (run 179): the cheapest edge into the print chain runs through NP=coNP? - the only open row with a proved seal one notch away (complement seal at poly/exp); the missing step is QUANTITATIVE.</text>\n'
       '      <text x="40" y="824" fill="#93a7bd" font-size="10.5">THE RECURSION: shape - ground-check - residual - re-shape; stop only when the ground certifies (indiscernibility is not identity - the record keeps the stop honest).</text>\n'
       '      ')
w = w[:ins2] + add + w[ins2:]
venn.write_text(w, encoding='utf-8')
print('panel 1e updated')
