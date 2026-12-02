from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a concept-formation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Explicit combinatorial constructions originals (ECCC TR01-018 Reingold Vadhan Wigderson entropy waves zigzag product simple explicit constant degree expanders from one constant size seed; ECCC TR06-134 extractors condensers from univariate polynomials condenser loses only seed entropy plus one bit condenses to rate 1 minus alpha; ECCC TR13-175 Guruswami Xing hitting sets low degree polynomials explicit S subset F_q^n size poly(n^d/delta) every nonzero polynomial vanishes on at most delta N points; ECCC TR15-006 dense testers locally explicit entry poly log time; ECCC TR21-151 locally testable codes constant rate distance locality tester reads q random bits rejects proportional to distance; ECCC TR26-178 optimal hitting set generators seed O(log(n/epsilon)) evidence supporting L=RL filter; Rabani Shpilka STOC 2009 explicit small epsilon net linear threshold functions match probabilistic bounds up to exponent; ECCC TR26-052 Hirahara Nanashima Pessiland iff gap ell^(1-o(1)) versus O(ell) revised ell/polylog ell constant regime conditional NP not in coAM)',
        'bounded checkable sets exist in abundance and generators explicit in ordinary complexity sense but guard2 fails in run119 sense no S1_2 or PV1 totality proof; guard3 fails hitting sets condensers expanders epsilon nets testers already named library relabeling is mis attachment not mint; product guards zero mint stops; strain test rejected Pessiland ell gap as different residual not adaptive SAT gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all conditionals NP not in coAM L=RL Pessiland OWF are filters',
        'a combinatorial-construction candidate yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Bounded arithmetic witnessing and self reducibility originals (SEP proof theory Hilbert epsilon substitution A(a) to A(epsilon x A(x)) quantifier elimination reflection F proves consistency T and T proves Pi0_1 A then F proves A; SEP Godel reflection principle entails Cons(F) cannot be generally provable in system derivability only relative to formal system; arXiv 2305.15235 unprovability strong lower bounds bounded arithmetic witnessing needs up to four quantifier blocks weaker formalizations encode complexity statement as collection of sentences; Herbrand theorem universal T proves forall x exists y phi quantifier free then finite disjunction of terms t1..tl if then else closure gives single t; KPT student teacher terms t_i(x,z_1..z_{i-1}) interact with falsifier constantly many rounds; arXiv 2507.19108 downward self reducibility TFΣ_i^P randomized dsr with Σ_i-1 oracle in PLS^Σ_i-1 Promise-FSAT dsr implies NP=coNP unless FP=PLS; ECCC TR25-045 conditional AC0 student teacher truth tables super fixed polynomial circuit complexity implies P not equal NP proof uniformity conjecture separates VAPC from V1=S1_2; SAT per variable recovery n+1 queries with accurate decision oracle UNSAT terminal trusted oracle bit not independent refutation)',
        'witness extraction returns l disjunctive terms or adversarial round strategy not single total generator single term needs if then else closure; totality theory relative Sigma^b_1 in S1_2 equals FP but reflection not provable inside system; SAT self reducibility is Turing reduction to accurate oracle reconstructs positive claim cannot verify negative Fig 10 :42 44; reversers restricted quantifier forms unproved premises theory relativity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; theory relative totality and oracle dependence are filters',
        'a bounded-arithmetic candidate yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Coresets epsilon nets property testing and CEGAR originals (Feldman arXiv 2011.09384 coreset small data summarization every possible query approximately same answer positive weights related weak epsilon net weights may depend on query sensitivity; Mustafa Varadarajan arXiv 1702.03676 epsilon net N subset X nonempty intersection each set of R cardinality at least epsilon|X| Haussler Welzl 1987 uniform random sample is epsilon net constant probability weak epsilon nets Q subset R^d not necessarily X; Goldreich ECCC TR10-082 dense graph testing property and distance parameter fixed before run; Parnas Ron Rubinfeld ECCC TR04-010 tolerant testing accepts epsilon1 close rejects epsilon2 far plain tester detects only far violations; Clarke Grumberg Jha Lu Veith CAV 2000 CEGAR abstract models admit spurious counterexamples analyze and refine abstract model counterexamples may come from behavior not in original model; Woodruff arXiv 1411.4357 sketching A equals S times P random matrix different object outside slice limitations distribution dependence; Goldreich property testing index; Pich Santhanam feasible anticheckers conditional)',
        'A outside slice in two senses non access verifier cannot reconstruct claim and unauthored provenance drawn by lottery or enumerated before question; warrant is ground residual that does not move when A or issuer moves reversers answer dependent construction authors pool distribution shift voids fixed guarantee epsilon threshold detects only far violations CEGAR terminating on abstract model certifies model not ground',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Pich Santhanam feasible anticheckers plus EF not p bounded conditional only',
        'a coreset candidate yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Direct constructive antichecker candidates originals (Lipton Young STOC 1994 simple strategies large zero sum games if SAT no poly circuits then for each n c set of n^O(c) formulae size n no circuit size n^c classifies more than two thirds exists by min max under hardness assumption no efficient generator; ECCC TR18-158 Gap-MCSP 2^beta n/c n versus 2^beta n not in Circuit N^(1+epsilon) implies NP not in Circuit poly MCSP truth tables; Oliveira Pich Santhanam Theory Computing 17 art 11 Anti Checker Lemma NP subset Circuit poly implies almost linear size circuits print S_f from truth table f constructive conditional over arbitrary MCSP truth tables generator size 2^(n+O(beta n)) not poly in n; ECCC TR26-052 Pessiland iff ell gap revised advice complexity sampling; CCC 2026 Khaniki Pich Sokolov Efficient Adversaries Condition 2 A poly size and circuit F if n^2 circuit B solves SAT on A then poly F(B) solves SAT on z efficiently provable in EF postulated not constructed avoiding anticheckers open; Pich localizability arXiv 2212.09285 antichecker fusion in S1_2 efficient SAT generation under standard hardness assumptions unconditionally open; Pich Santhanam arXiv 2312.08163 Theorem 3 S1_2 proves p time f outputs A^SAT_n and satisfying assignments y_x every n^k circuit errs some x in A plus EF not p bounded; Chen et al arXiv 1911.08297 localizability refutes Anti Checker Hypothesis Corollary 61)',
        'three guards explicit efficiently generable NP verifiable membership SAT truth tables S1_2 provable generator each treated singly none all three together guards fail; closest candidate CCC 2026 Condition 2 postulated not constructed; Pich Santhanam feasible anticheckers among assumptions only unconditional witness nonuniform Lipton Young; Chen et al refute uniform efficiently generatable antichecker family outright',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap unconditional; no Boolean crossing; EF not p bounded Condition 2 implies NP not in Circuit n^ell Gap-MCSP lower bound all conditional filters',
        'a direct-antichecker candidate yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'inward track: gap measures what frame cannot hold, mint the requested feasible antichecker A; conditional A only under NC1/feasible anticheckers;'
new = 'inward track: gap measures what frame cannot hold, mint the requested feasible antichecker A; + combinatorial/bounded-arithmetic/coresets/direct-antichecker candidates: guards fail singly and strong uniform version refuted; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 120: candidates for the requested minted term (WATSON derived) (2026-11-29)
Four differing closures tested the shape of a candidate A: explicit, bounded, checkable, generator
provable in a weak system, no class-change, real crossing back. All close negative.
 - Combinatorial: bounded checkable sets abundant, but guard 2 fails (no S1_2 totality) and guard 3
   fails (already named terms; relabeling is mis-attachment). Strain test rejects Pessiland ell-gap.
 - Bounded arithmetic: Herbrand/KPT give disjunctive or round-based witnesses, not one total generator;
   totality theory-relative; SAT self-reducibility reconstructs positive claims but cannot verify UNSAT.
 - Coresets: A outside the slice in two senses (non-access + unauthored provenance); reversers answer
   dependence, distribution shift, epsilon-threshold partial detection, CEGAR stopping on the model.
 - Direct anticheckers: closest candidate (CCC 2026 Condition 2) is postulated; Pich-Santhanam put
   feasible anticheckers among assumptions; Chen et al refute the Antichecker Hypothesis outright.
Derived: each guard is treated singly, none is certified together; no candidate minted. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 120 CLOSED with four WATSON-derived candidate rooms (combinatorial / bounded arithmetic / coresets / direct anticheckers):
  - COMBINATORIAL: expanders, lossless condensers, hitting sets, dense testers, LTCs and epsilon-nets
    give bounded sets with checkable properties and explicit ordinary-time generators. Guard 2 fails
    in the run-119 sense: none is proved total in S1_2 or PV1. Guard 3 fails outright: these are already
    named library terms, so relabeling one as A is mis-attachment (Fig 5 :13). Product of guards = 0,
    mint stops. Strain test rejects the Pessiland ell-gap as a different residual (OWF/CMMSA, coAM
    conditional, constant-ell regime), not the adaptive SAT gap.
  - BOUNDED ARITHMETIC: Herbrand gives l disjunctive terms, KPT a round-based student-teacher strategy;
    collapse to one generator needs if-then-else closure. Totality is theory-relative (Sigma^b_1 in S1_2
    equals FP, but reflection is not provable in the system). SAT self-reducibility is a Turing reduction
    to an accurate oracle: it reconstructs a positive assignment in n+1 queries but the UNSAT terminal is
    a trusted oracle bit, not an independently checkable refutation (Fig 10 :42-44).
  - CORESETS: A is outside the slice in two senses — non-access (verifier cannot reconstruct the claim)
    and unauthored provenance (lottery or enumeration before the question). Four reversers live:
    answer-dependent construction authors the pool, distribution shift voids a fixed guarantee,
    epsilon-threshold testing detects only far violations, CEGAR can terminate on the abstract model.
  - DIRECT ANTICHECKERS: Lipton-Young existence by min-max under hardness with no generator; OPS makes
    it constructive under NP subset Circuit[poly] over MCSP truth tables with generator size 2^(n+O(beta n));
    CCC 2026 Condition 2 is essentially the requested A but POSTULATED, with avoiding anticheckers open;
    Pich-Santhanam put S1_2-proved SAT anticheckers among the assumptions of Theorem 3; Chen et al
    Refute the Anti-Checker Hypothesis (Corollary 61). Each guard is treated singly; none certified together.
Derived: no candidate for the requested term is minted; all implications remain conditional filters. No
source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap
unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. No P vs NP claim.

WATSON ADDENDUM - PROXIMITY IS NOT CONTAINMENT (user correction, 2026-11-29):
The user corrected the framing of the nested-spine question: not rank, PROXIMITY. Fig 13 :10 lists
"near, far, between, contained" as terms of space; Fig 13 :35-37 "adjacency is not duration, an
ordering is not a pathway, a pathway is not a direction. If two members drew on the same underlying
fact, their agreement would carry no information" — proximity and containment are DISTINCT frames,
neither a rank (Fig 13 :4-5). The nested spine draws proved containment; the proposed entropy/chaos
mapping draws nearness. Fig 13 :28-32 does govern chaos from a compounding remainder and detail
discarded at a crossing reappearing above it as noise, and Fig 4 :27-35 governs loss with no top, but
NO figure line orients EXPSPACE/NEXPSPACE as an origin or P/NL as outermost. Per WATSON, that is a
gap for Isaiah, not a licence for the world to decide. Containment is binary, not a distance; a
proximity map would need its own metric, figure line and receipts. Spine unchanged; proximity is an
unmade relation. No P vs NP claim.
"""
r = r.replace('one composition, eight rules, four open premises, no receipt. No P vs NP claim.\n\nWATSON ADDENDUM - PROXIMITY', 'one composition, eight rules, four open premises, no receipt. No P vs NP claim.\n\nWATSON ADDENDUM - PROXIMITY', 1) if False else r
record.write_text(r, encoding='utf-8')
print('record appended')
