from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a pattern-matching result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Model selection and information criteria originals (Akaike 1973 information theory extension maximum likelihood AIC ranked candidate models penalty not verdict only consistent infinite dimensional efficient limit; Schwarz 1978 BIC minus 2 log p y theta m plus k log n complexity atom shrinks space finite true model consistent else removes answer faster; Rissanen MDL math 0406077 two part L(D) min H L(H)+L(D|H) Occam computable universal code keeps cut honest; Grunwald MDL tutorial 1005.2364 overfitting lowers training error favors wrong winner; Lee Sun Taylor Tibshirani 1311.6238 exact post selection inference condition selection event ranked cut not verdict; Casella Consonni 0903.3620 consistency and minimax rate dichotomy selector consistent identification inconsistent prediction selects true model away; geometric Occam adap org 9601001 razor relative true distribution simplicity alone filter; bridging AIC BIC 1508.02473 same cut right finite wrong infinite ground decides which ranking valid adaptivity keeps cuts ranked reversible)',
        'penalty atom k log n L(H) shrinks candidate space eliminations compound when discarded model licensed ground nested likelihood ratio MDL adequate code reversers criterion inconsistent truth AIC finite BIC infinite overfitting wrong winner post selection rank as verdict irreversible stepwise discard',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; statistical filters only',
        'a model-selection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Branch and bound and alpha beta pruning originals (A star Hart Nilsson Raphael admissible optimistic lower bound monotone consistency h(x) less than d(x,y)+h(y) no re expansion relaxing admissibility speeds at expense optimality; Knuth Moore alpha beta perfect move ordering best first only first child type two nodes searched others deeper more leaves survive surviving set function schedule; basis reduction branching complexity arXiv 0907.2639 reformulation solves almost all instances rootnode representation shrinks space preserves feasible set; Basu branch bound cutting planes 2011.05474 cutting plane halfspace valid integer hull list convex subsets guaranteed contain optimal point discard when objective less than LB cut validity admissibility tree proof only all leaves certified; ECCC TR21-141 search to decision reductions approximate bound not safe pruning certificate useless oracle lemma bounds budget filters not verdicts; Lipton Young hard multisets conditional nonconstructive; Pich Santhanam conditional; polynomial time cardinality 2023 ell gap p cardinality spacing sparse tower language not antichecker)',
        'admissible bound never overestimates cut valid integer hull list invariant guaranteed contain optimum consistency order stable; relaxed heuristic invalid cut shrinks speeds deletes optimum reverse exhibit feasible point pruned region; surviving set function schedule alpha beta type two A star tie breaking B and B node selection permute order different survivors small tree certifies schedule not instance; pruned tree proof absence only every leaf certified',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; TR21-141 bounds filters Lipton Young conditional',
        'a branch-and-bound result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Feature selection and ablation originals (Guyon Elisseeff 2003 selecting most relevant suboptimal when variables redundant subset useful may exclude redundant relevant variables two useless alone useful together wrapper filter embedded; SVM RFE Guyon 2002 top ranked eliminated last not individually most relevant smooth muscle gene J02854 tissue composition not cancer normal distinction; feature removal unifying explanation arxiv 2011.03623 explaining by removing sets impact cut instrument ranking proposal not verdict; Shapley LOCO 2303.05981 perfectly correlated X1 drop no accuracy loss LOCO zero but beta1 large correcting correlation Faustian bargain installs other bias; challenges variable importance correlation 2402.03447 knockoff anticheck only below corr 0.5 corr X1 X tilde equals 2 corr X1 X2 minus 1 no free lunch high correlation; confound leakage 2210.09232 removal information reveal or confound leakage no definitive exclusion procedure shuffled feature probes; synthetic lethality Nature 2005 BRCA dysfunction sensitizes PARP inhibition no effect functional HR same cut cause revealer one ground null another; ablation treatment effect 2410.15560 excluding propensity score no performance loss 21 percent less time cheap wrong cut)',
        'remove variable reveals cause common cause shortcut masking confound or second hit synthetic lethal destroys mechanism when individually uninformative XOR correlated partner substitutes knockdown deletes system under test ranking promoted verdict; cheapness not evidence 21 percent time no loss ground decides reversers correlated features redundancy knockdown removes system ranking verdict confound leakage',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ablation analogies filters',
        'an ablation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Delta debugging and program slicing originals (Zeller Hildebrandt TSE 2002 ddmin generalizes failing test minimal still failure 896 lines to 1 95 actions to 3 undoing changes caveat monotone failure; Cleve Zeller AADEBUG 2000 minimality by test alone needs all 2 to power c minus 1 subsets exponential ddmin guarantees 1 minimal analysis shows absence causality only testing presence STRIPE real not potential causality; Harman Hierons slicing Weiser 1984 static larger all executions dynamic smaller single input slice faithful projected behavior errors omission in no slice; SIGPLAN 2021 test case reduction triggersBug oracle reducer converges accepted witness coarse wrong oracle different phenomenon domain agnostic cannot know validity; Tao Xue EASE 2025 PMA monotonicity unambiguity consistency assumptions often fail global optimum NP complete focus local 1 minimality ranks cuts evidence skips 16 of 28 tests; Marques Silva Janota 1402.3011 minimal set monotone predicate SAT oracle partial truth assignments A(X) no NP verifiable antichecker; ECCC TR05-126 Min DNF NP complete truth table minimal witness not proof; Fuzzing Book deterministic valid inputs UNRESOLVED reductions fail best O(log n) worst O(n squared))',
        'ddmin accepted cut becomes new c elimination compounds cheap new atom shrunk space wrong cut non monotonic failure undoing change two causes intersection passes invalid witness returns smaller faster 1 minimal different failure mode cuts ranked reversible with provenance test ground decides sealed room deterministic monotone valid inputs; reversers reduced input changes failure slice loses causal path minimized witness not original phenomenon output as proof',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MSMP partial truth assignments not antichecker Min DNF NP complete',
        'a delta-debugging result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'describe R in effect terms before lookup, matching is one-pass check not search; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'describe R in effect terms before lookup, matching is one-pass check not search; + model-selection/branch-and-bound/ablation/delta-debugging: elimination compounds only after arrival, cuts must be ranked and reversible, a wrong cut speeds up by removing the answer; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 130: elimination after arrival (WATSON derived) (2026-11-29)
Fig 9's third question mined: elimination compounds here and only here; a wrong cut removes the answer
and speeds up, so keep every cut ranked and reversible. Four differing rooms all close negative.
 - Model selection: AIC/BIC/MDL penalties are ground-relative ranks; the same cut is right for a finite
   true model and wrong for an infinite-dimensional one; post-selection inference must condition.
 - Branch-and-bound: admissible bounds and valid cuts keep the optimum in the list; the surviving set
   is a function of move order, so a small tree certifies the schedule, not the instance.
 - Ablation: XOR variables useless alone are necessary together; correlation makes LOCO read zero;
   the same knockdown is cause-revealing in BRCA-deficient and null in BRCA-proficient cells.
 - Delta debugging: ddmin compounds (896 lines to 1), but non-monotonic failures return a faster 1-minimal
   witness of a different failure mode; a truth table is not a sealed room.
Derived: narrowing gets close, the ground decides; cuts must carry provenance and rollback.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 130 CLOSED with four WATSON-derived elimination rooms (model selection / branch-and-bound / ablation / delta debugging):
  - MODEL SELECTION: BIC's k log n is consistent for a finite true model, AIC's penalty efficient for an
    effectively infinite-dimensional truth — same cut, different ground. MDL ranks by compression but
    compounds only with an adequate code. Consistency/minimax dichotomy selects the true model away under
    prediction loss; post-selection inference must condition on the selection event; irreversible stepwise
    discarding turns a fast cut into permanent loss.
  - BRANCH-AND-BOUND: admissible A* bounds and cutting planes valid on the integer hull keep the invariant
    "guaranteed to contain the optimal point"; consistency makes pruning order-stable. Relaxing admissibility
    buys speed and forfeits the optimum. Alpha-beta move order, A* tie-breaking and B&B node selection make
    the surviving set a function of the schedule — a small tree certifies the schedule, not the instance.
    ECCC TR21-141's useless-oracle lemma: an approximate bound alone is not a safe pruning certificate.
  - ABLATION: XOR variables useless alone are necessary together; LOCO/permutation importance reads zero
    under perfect correlation while beta is large and knockoff independence fails above corr=0.5; redundancy
    makes a 21%-time-saving cut look harmless; BRCA/PARP synthetic lethality makes the same cut cause-revealing
    in one background and null in another; SVM-RFE's rank-1 gene tracked tissue composition, not cancer.
  - DELTA DEBUGGING: ddmin compounds (896 lines to 1), but non-monotonic failure (undoing change, two causes
    whose intersection passes, invalid oracle) returns a smaller, faster 1-minimal witness of a different
    failure mode. 1-minimality is local; exact minimality needs 2^|c|-1 tests. Cuts need provenance and rollback;
    only testing shows causality. Fig 9 :44: determinism, monotone space and valid inputs are the sealed-room
    walls. MSMP's A(X) is partial truth assignments, not an NP-verifiable antichecker set.
Derived: elimination compounds only after arrival; narrowing gets close, the ground decides, and cuts stay
ranked and reversible. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
