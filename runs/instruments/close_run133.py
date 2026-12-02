from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a microbiome-substitution result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Visual working memory object slots originals (Luck Vogel 1997 capacity features conjunctions four objects sixteen features retained distributed objects integrated object not feature count; Cowan 2001 magical number 4 central limit chunks pure versus compound compound estimates average over chunks hides single chunk; Treisman Gelade 1980 feature integration illusory conjunctions features combine incorrectly attention overloaded features attach wrong object; Bays Husain 2008 dynamic shifts limited resources precision proportional allocation power law no discontinuity four items; Vogel Machizawa 2004 neural activity amplitude modulated number objects plateaus asymptotically at capacity; van den Berg 2012 variable precision items never discarded completely encoding quality very low; Kravitz Behrmann 2011 space object feature attention interact cued object slice not scene wide field)',
        'global error many to one from slot vector to scalar high mean compatible one unreadable slot no index which failed binding failure feature inventory globally correct feature wrong slot perceived change residual inside slice not zero unreadable no evidence not certified null treating unreadable zero false absence',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; psychophysics filters',
        'a working-memory-slot result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Fault detection and isolation originals (Eichler 2023 residual based methods sensor wise h_it abs r_it per slot aggregated Frobenius norm global one mu sigma pair missed unit DS04 detection later waiting cycle N wait threshold tau_i mu_i plus 3 sigma_i; Ding 2022 orthogonal projection residual vector r_I I minus P_I u y leftover term strictly positive while observer residual r_0 stays zero gap metric delta 0 iff V U 1 iff V perp U continuous Hilbert subspace distance; XFEL parity space 2202.02051 residual r_i P_i indexed per relation common mode detuning cancels yielding zero residual GLR below threshold heavy detuning single signal same reaction switch RF; Khorasgani 2110.15385 residual analytical redundancy relation minimal sensor set insensitive f_j isolation rule; CAV 2605.02235 r_k^i per node gain K tuned r_j r_i greater 1 epsilon FAR slider; printer 2412.07545 residual energy scalar threshold downstream classifier; COMET 2610.29816 anonymous detection flag not diagnosis fake quench indistinguishable)',
        'residual generator one analytical redundancy relation per subset sensors indexed i aggregation forbidden global number masking positive residual projected away r_0 zero leftover positive common mode cancellation zero residual thresholds waiting cycles second mask structured residual signature authored expected fault insensitivity f_j reversers global alarm threshold FAR identity erased',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; gap metric continuous not SAT gap',
        'a fault-detection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Slice based evaluation originals (Sagawa group DRO 1911.08731 generalization gap small average large worst group R theta max_g E_Pg ell naming attaining group smallest groups 15 examples C over sqrt n_g adjustment; Hardt Price Srebro 1610.02413 equalized odds accuracy equally high all demographics max conditional ROC oblivious tests cannot read causal; WILDS 2012.07421 standard training lower OOD than ID single in distribution aggregate not verdict under shift per dataset per shift evaluation; Domino 2203.14960 high overall accuracy systematic errors coherent slices unlabeled slice not read slot 1235 settings; Chaudhuri 2023 throwing away data improve worst group tails determine worst group 1 percent aggregate 100 percent minority error; Simpson pooled reversal partition back door; Wager Athey causal forests heterogeneous effects average not heterogeneous under sampled subgroup no readable interval; MIT data centric 2024 average under represents rare failures 0.8 percent light men versus 34.7 percent dark women)',
        'aggregate L sum w_g L_g destroys index g live residual small weight slot cancels global near zero with live slot legal state unreadable not absent no label magnitude below noise worst group max_g restores index names attaining group target where to look reversers global accuracy verdict slice chosen after results cancellation subgroup too small',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; evaluations filters',
        'a slice-evaluation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Simpson paradox ecological fallacy and aggregation bias originals (SEP Simpson 2026 weighted average mechanism p(S T) averages different composition weights Yule association paradox alpha(D_i) zero all i yet alpha(D) nonzero amalgamation no basis distinguishing confounder mediator statistics alone; Wikipedia Simpson Berkeley 44 men 35 women pooled female favoring within departments kidney stones A better both sizes B better pooled 83 78 correct interpretation not determined observing tables paradox specific stratification; Robinson 1950 ecological fallacy state illiteracy immigration minus 0.53 individual plus 0.12 aggregate covariance cross individual terms; Will Rogers phenomenon moving observation raises both group averages global unchanged; Stein 1956 Efron Morris 1977 vector risk improvement coexists per coordinate worsening dont know which improved; AEO 2609.35077 pooled positive effects reverse collapse zero domain fixed effects; arXiv 2511.00748 redundant paradoxes equivalent subsets over 40 percent datasets; Pich Santhanam anticheckers conditional unproven assumption no receipt)',
        'global R composition weighted summary sign opposite every slot treating global per slot category error frame transform needs pose grouping intervention causal frame confounder mediator not statistics alone global R no readable meaning until pose fixes slices weights reversers global as truth grouping chosen after reversal per slot effect too small without pose',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; complexity references filters',
        'an aggregation-paradox result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'capability is agent-and-habitat, habitat enumerated not composed, introduce never subtract, synthetic solve proves wiring never capability; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'capability is agent-and-habitat, habitat enumerated not composed, introduce never subtract, synthetic solve proves wiring never capability; + working-memory/fault-detection/slice-eval/aggregation-paradox: residual measured per slot never a global number, unreadable is not absent, masking projects away live mass; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 133: the residual is a slice, measured per slot (WATSON derived) (2026-11-29)
Fig 1 mined for the first time: R is per slot, never one global number; what cannot be perceived yet
is residual and cannot be read. Four differing rooms all close negative.
 - Working memory: global error many-to-one; illusory conjunctions keep feature inventory correct with
   wrong binding; capacity plateau makes residual unreadable, not zero.
 - Fault detection: residual generators indexed per component; masking projects positive part away while
   r_0 reads zero; thresholds and global alarms erase slot identity.
 - Slice evaluation: aggregate loss destroys the index; global near zero with one live slot is a legal
   state; worst-group max_g restores the index and names where to look.
 - Aggregation paradoxes: a global summary can reverse every per-slot effect; the frame transform needs
   a pose (grouping/causal frame) that statistics alone cannot supply.
Derived: never read one global residual; ask the slot, the live mass, the leftover, and readability.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 133 CLOSED with four WATSON-derived per-slot rooms (working memory / fault detection / slice evaluation / aggregation paradoxes):
  - WORKING MEMORY: global error is many-to-one from the slot vector to a scalar. Illusory conjunctions
    keep the feature inventory correct while a feature sits in the wrong slot. The neural reading plateaus
    asymptotically and items are "never discarded completely, but encoding quality can be very low" — low
    precision is unreadable residual, not absence.
  - FAULT DETECTION: a residual generator is one analytical-redundancy relation over a subset of sensors,
    indexed i; aggregating into ||r||_F is the forbidden global number (missed a unit entirely). Masking
    projects the positive part away — Ding's r_0 = 0 while the leftover is strictly positive; Eichler's
    common-mode cancellation yields zero residual under heavy detuning. Thresholds and waiting cycles are
    a second mask; a structured residual's isolation signature is authored from the expected fault.
  - SLICE EVALUATION: aggregate L = sum w_g L_g destroys the index; a global R near zero with one live slot
    is a legal state. Worst-group R = max_g E_Pg[ell] restores the index and names the attaining group.
    A 1% aggregate error can be 100% on a minority group; an unlabelled slice is not a read slot.
  - AGGREGATION PARADOXES: the global is a composition-weighted summary whose sign can be the opposite of
    every slot (Yule's paradox: alpha(D_i)=0 for all i yet alpha(D)!=0; Berkeley; kidney stones; Robinson's
    -0.53 vs +0.12). The frame transform needs a pose (grouping/intervention/causal frame); "there is no
    basis for distinguishing confounder from mediator using statistics alone."
Derived: the residual is always a slice — ask the slot, the live mass, the leftover, and readability.
No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
