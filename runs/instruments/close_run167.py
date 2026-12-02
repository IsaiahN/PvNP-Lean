from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a grounding-a-bound result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Falsification severe testing originals (SEP Popper criteria refutation laid down beforehand attempted refutations jury verdict accepted statement need not true; scientific method ad hoc auxiliary hypotheses save theory science risky potential falsifiers; Lakatos negative heuristic hard core protective belt modus tollens redirected; pseudoscience immunising strategies facsimile science; Mayo insevere tests logically falsifiable but immunised severity would probably have found flaws data dredging outcome switching; Dale 2209.12066 VC finite short run surprise bounds nowhere density no crossing)',
        'claim installed by violation slot fixed before test badge with no slot convention not ground pre declared refutation diagnostic what observable would break reversers ad hoc immunisation test pass whatever badge no slot',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; surprise bounds filters',
        'a falsification-severe-testing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Saturated instruments originals (detection limit lowest quantity distinguished blank level decision arbitrary policy beta error 50 percent; ceiling effect instrument range not phenomenon mistaken no effect; censoring value only partially known limit reading; Nyquist alias above fs 2 indistinguishable undersampling not reversible; Armbruster LoB LoB highest apparent blank ability measure nothing; HDR microscopy saturated regions cannot differentiate ground truth manual segmentation; Tobit clipped threshold hidden state filter; Simpson pooled trend reverses correct interpretation not data alone)',
        'saturated reading channel failure loss contact not world maximum clipping many to one LoD authored blanks pooled reverse reversers ceiling true maximum pooled measurement limit authored screened samples',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; metrology filters',
        'a saturated-instruments result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Impossibility as verdict originals (SEP Bell no theory satisfying conditions reproduce QM CHSH S rho at most 2 for every lambda QM 2 sqrt 2 premises explicit; Kochen Specker finite 117 18 rays no valuation noncontextual conditional premises; Godel G F mechanically produced neither provable nor refutable indexed F take axiom provable; computability r e inference silent non membership decidable iff complement r e diagonal K budget independent; Bell 1964 inequality no reference QM tells not what QM IS but NOT; NP completeness short witness yes absence not short certificate NP coNP; BGS oracles both ways relativizing cannot resolve; P versus NP inequalities unproved)',
        'no go quantified verdict over whole closure returns shape not name certificate finite checkable budget independent reversers impossibility from search naming missing atom conditional no go unconditional BGS oracle not antichecker',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional no go filters',
        'an impossibility-as-verdict result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Refutability minimal basis originals (underdetermination Duhem experiment not tell where error Quine latitude statements reevaluate infinite curves finite data; Quine no statement immune Carnap tolerance language choice pragmatic; logical constants little consensus Carnap convention categorical syncategorematic McGee wombat surprising counterexample; functional completeness minimal functionally complete NAND NOR sole sufficient one element basis; Post lattice B complete iff not five classes B SAT NP complete iff nonimplication generated else polynomial continuum clone cardinality lexical warning; Pich Santhanam conditional anticheckers EF not p bounded; efficient adversaries conditional EF canonical pair; localizability barrier approximation magnification NC1)',
        'minimality refuted derive member gradient first or seventh genuine not composition continuum smoothness rejected open indeterminacy not third verdict Duhem Quine underdetermination reversers basis inspection refutation redefinition indeterminacy proof either side',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional and barrier filters',
        'a refutability-minimal-basis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'universal-physical-computation/intrinsic-resource-pricing/two-currencies-held-apart/grounding-a-bound: machine as world is ground not frame, bounds intrinsic prices of states, space seals by revisitable counting time cannot re-enumerate, a bound grounded only if it can be violated; conditional A only under NC1/feasible anticheckers'
new = 'universal-physical-computation/intrinsic-resource-pricing/two-currencies-held-apart/grounding-a-bound: machine as world is ground not frame, bounds intrinsic prices of states, space seals by revisitable counting time cannot re-enumerate, a bound grounded only if it can be violated; + falsification/saturated-instruments/impossibility-as-verdict/refutability-minimal-basis: install what can be violated, saturated reading is channel loss not verdict, unreachability certified over whole closure returns shape, minimality refutable from either side with indeterminacy the open case; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 167: install what can be violated (30 Nov 2026)
 - Falsification: a claim installed by a violation slot fixed before the test; badge without slot is convention.
 - Saturated instruments: a clipped/pooled reading is channel failure, not a verdict about the ground.
 - Impossibility: a no-go quantifying over the whole closure returns a shape, not the name of a missing primitive.
 - Refutability of minimal basis: refuted from either side; if neither, indeterminacy is unresolved, not a verdict.
Derived: a bound earns standing by a violation slot; saturation is channel loss; unreachability is a certificate;
indeterminacy is the open case. Reversers named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 167 CLOSED with four WATSON-derived falsifiability rooms (falsification / saturated instruments / impossibility as verdict / refutability of minimal basis):
  - FALSIFICATION: Fig 10 :16-19 "install what can be violated." A claim earns standing by a violation slot fixed before
    the test (Popper's pre-declared criteria, Mayo's severity). Reversers ad hoc immunisation (Lakatos protective belt),
    a test designed to pass whatever happens (data dredging, outcome switching), and a falsifiability badge with no slot.
  - SATURATED INSTRUMENTS: Fig 10 :24-29 "the ground does not decay, the channel does... saturated metrics, pooled
    readings... the output is not a verdict, it is you have lost touch." A ceiling/clip is a many-to-one channel map;
    LoD beta error 50 percent and LoB is authored from blanks. Reversers ceiling as true maximum, pooled metric as
    measurement, limit authored from screened samples. Simpson's reversal shows pooling is aggregation, not ground.
  - IMPOSSIBILITY: Fig 13 :130-134 "Unreachable is a verdict here, not a silence"; :132-133 "a shape rather than a
    name." A no-go is a certificate quantifying over the whole closure (CHSH for every lambda, KS ray graph, G_F
    mechanically produced, diagonal K), budget-independent. Reversers impossibility from a search trace, naming the
    missing atom (would mean holding it, so re-index), and a premise-dependent no-go made unconditional (BGS).
  - REFUTABILITY OF MINIMAL BASIS: Fig 13 :142-144 "both are refutable." Refuted by deriving a member (gradient first)
    or by a genuine seventh; continuum was rejected as smoothness over space/time. If neither, the case is
    INDETERMINACY, explicitly unresolved — not a third verdict and not evidence for either side (Duhem/Quine
    underdetermination). Reversers basis declared by inspection, refutation blocked by redefinition, indeterminacy
    declared as proof.
Derived: a bound earns standing by a violation slot; saturation is channel loss, not verdict; unreachability is a
  certificate over a closure returning a shape; indeterminacy is the open case. No source constructs an explicit
  NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP. Reversers
  named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
  No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
