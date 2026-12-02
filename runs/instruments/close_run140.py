from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an absolute-security result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Axiom independence originals (SEP Frege Hilbert independence shown interpreting geometric terms so AX express theorems background B while I negation theorem B relative consistency; Hilbert 1899 Foundations geometry group I II IV existence half parallel axiom demonstrable uniqueness half independent sphere interior non Euclidean model; arXiv 2611.11443 three redundancies order axioms symmetry betweenness existence trichotomy second plane separation each dictates which part independence model violate minimal basis per presentation audit; arXiv 2401.11904 toward independent Tarski axiom limited well defined property instead minimize number any cost Gupta reintroduced A15 makes A6 theorem split Pasch A7 A14 Euclid A10 to Proclus A10 prime add decidability A0 verify equivalence Coq original SST independence remains open; arXiv 1306.0066 five segment rewrite omits axiom proves theorem modularity minimality opposite; SEP CH Godel L Cohen forcing independence relative ZFC Woodin axiom star Omega conjecture unproved; constructive geometry 1407.4398 intuitionistic two Euclidean fields Playfair not imply Euclid 5 Kripke models real valued functions; SEP early set theory Zermelo 1908 choice dubious hypothesis convention)',
        'primitive certified countermodel other axioms hold it fails produced member derivable splits named axiom exchange minimality relative background theory logic presentation authored equivalence redundancy intentional modularity reversers weakened logic primitivity convention minimal under authored equivalence',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Woodin axiom A and aleph bounds filters',
        'an axiom-independence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Minimal sufficient statistics originals (bactra sufficient statistics minimal both necessary sufficient as informative data computable any other sufficient coarsest likelihood preserving partition x1 equivalent x2 iff proportional likelihood universal construction; Basu ancillarity dual sufficiency conditional distribution X given T parameter independent maximal ancillary dual minimal sufficient minimal sufficient essentially unique constructible maximal ancillaries not; Tishby information bottleneck relevant information I x y shortest code preserve max Y relative target; Shalizi causal states eta1 smaller eta2 if computable from eta2 minimal computable any other conditional distribution equality not linear correlation VLMM produced repackaging; SDR survey Ghojogh central subspace intersection all dimension reduction subspaces Li 1991 beta k not identifiable without structure SIR linearity condition fitted family relative; Markov boundary Wan 2026 smallest Bayes sufficient set unique inclusion minimal full feature set also Bayes sufficient population sufficiency cannot distinguish costs variance sigma squared F k over n marginal correlation not sufficient; ECCC TR17-144 Muller Pich feasibly constructive succinct weak circuit lower bounds anticheckers A truth tables; CCC 2026 Condition 2 provably constructive A EF proof conditional NP not Circuit n ell)',
        'minimal statistic coarsest likelihood partition no member produced others delete one theta dependence lost ancillary primitive carries zero parameter info variance no info reversers sufficiency relative model hides theta sufficient only fitted family redundancy invisible nonlinear dependence; agent true flag for antichecker A downgraded filter conditional existential no receipt',
        'DOWNGRADED agent true flag ECCC TR17-144 and CCC 2026 A conditional existential no ground certified receipt; no ell-gap unconditionally; no Boolean crossing',
        'a minimal-sufficiency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Bases and generating sets originals (matroid theory 1409.3503 basis exchange Steinitz all bases equicardinal rank coloop vector not span others; Schrijver matroids spanning contains base inclusionwise minimal spanning bases independent spanning circuit inclusionwise minimal dependent smallest witness member produced exchange Grassmann 1862 Steinitz 1913; Apery 2302.09647 numerical semigroup unique minimal generating set S star minus S star plus S star g generator iff not sum two nonzero not closure S without g quotient I J iff I equals z plus J; AMS Notices 2005 Groebner basis no minimality requirement any finite subset containing G also basis minimality imposed separately reduced; GB composition survey 1801.10201 minimal LT p not in ideal LT G minus p relative chosen monomial order not invariant; Mathlib invariant basis number commutative Noetherian division ring counterexample quotient ac 1 bd 1 ab cd IBN not rank R End V R n isomorphic R m; quasigroups 2402.00133 Frattini subgroup non generators MGS magmas NP complete groups P; IJAC 2002 X generates A P complete smallest generating NP complete Phi membership coNP complete)',
        'genuine generator g not closure S without g coloop outside span non generator Frattini subuniverse minimal removal strictly shrinks closure exchange equicardinal rank reversers minimal under restricted equivalence quotient term order Frattini redundant kept cheap Groebner basis independence depends coefficient ring IBN fails End V',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT to semigroup classifications into algebra never back out',
        'a basis-independence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Sensor placement originals (1507.07205 minimum sensor robust observability loss one arbitrary sensor or link NP hard robust second weighted set cover; 1711.08264 minimum sensors structural observability index at most k NP complete fixed k greater 2 linear directed trees self loops greedy 1 minus 1/e; 1306.2491 Gramian trace modular globally easy optimum score not witness cheap high energy sensor leaves min eigenvalue near zero cardinality and conditioning different purchases; 2307.08923 functional observability structural minimal sensors NP hard supermodular greedy approximation reconstructible reading observable from others idle full state primitive function; 1210.6724 enumerate all minimal input configurations dedicated inputs polynomial structure duality output matrix; 1712.06511 randomized subset observability Gramian approximately equal metric specific min eigenvalue inverse trace need more samples nonsingular only if original observable; 1011.3854 compressed sensing sparse recovery minimal measurements incoherence isotropy sparsity prior model conditional; 2106.15374 polynomial time structurally observable graphs finite field Boolean networks minimum pinned node)',
        'sensor primitive iff removal loses observability rank Gramian singular structural rank fails target reading already functionally observable from rest derived minimal observable no idle member but not conditioning robust regime dependence reversers cheapness mistaken primitivity modular trace score observability authored model nominal placement treated robust',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Boolean networks finite field not SAT truth tables',
        'a sensor-placement result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'a rule no real occupant can meet is an idealisation, declare the stake and the residual instead; conditional A only under NC1/feasible anticheckers'
new = 'a rule no real occupant can meet is an idealisation, declare the stake and the residual instead; + axiom-independence/minimal-sufficiency/bases/sensor-placement: a generator must not be in the closure of the others, minimality relative to theory, logic, model and metric; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 140: a generating set must not contain what it produces (WATSON derived) (2026-11-29)
Fig 13 :41-50 mined: each member indivisible, remove one and something stops. Four differing rooms all
close negative; one agent true flag downgraded.
 - Axiom independence: primitivity certified by a countermodel, relative to background theory, logic and
   authored presentation; Hilbert splits the parallel axiom into a produced half and a primitive half.
 - Minimal sufficiency: coarsest likelihood-preserving partition; a produced statistic kept as a primitive
   adds variance without parameter information. Model-relative and fitted-family-relative.
 - Bases: genuine generator iff g is not in cl(S minus g); its complement is the Frattini non-generators.
   Minimality relative to equivalence and term order; a Gr\"obner basis need not be minimal.
 - Sensor placement: primitive iff removal loses observability rank; minimality relative to structure and
   metric, cheapness mistaken for primitivity (modular Gramian trace).
Derived: test each member by removal and countermodel, not by cheapness or declaration. Flags downgraded.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 140 CLOSED with four WATSON-derived minimal-generating-set rooms (axiom independence / minimal sufficiency / bases / sensor placement):
  - AXIOM INDEPENDENCE: a sentence is primitive only if a counterinterpretation makes every other axiom true and
    it false (SEP Frege-Hilbert; Hilbert's sphere-interior model). Hilbert splits the parallel axiom into a produced
    existence half and an indivisible uniqueness half; three redundancies remain in the order axioms. The certificate
    is relative to background theory, logic (constructive Playfair vs Euclid 5), and authored presentation (Coq
    equivalence). Redundancy can be intentional — modularity pulls against minimizing at any cost.
  - MINIMAL SUFFICIENCY: the minimal sufficient statistic is the coarsest likelihood-preserving partition; a produced
    statistic kept as primitive adds variance without parameter information (ancillarity). Sufficiency is relative to
    a model that can hide theta, to the fitted family, and nonlinear redundancy is invisible to marginal selection.
    FLAG DOWNGRADE: the agent returned constructs_set_A=true citing ECCC TR17-144 and CCC 2026 Condition 2; both
    conditional/existential with no ground-certified receipt. Downgraded to FILTER under Fig 9 :60.
  - BASES: a genuine generator iff g is not in cl(S minus g) (coloop, outside span, numerical-semigroup generator);
    its complement is the Frattini subuniverse of non-generators. Exchange buys equicardinal bases and rank.
    Reversers minimality under a restricted quotient or term order, a redundant generator kept because a Groebner
    basis has no minimality requirement, and independence depending on the coefficient ring (IBN fails for End_F(V)).
  - SENSOR PLACEMENT: a sensor is primitive iff deleting it loses observability rank; a reading reconstructible from
    the rest is derived. Minimality buys no idle member but not conditioning — Gramian trace is modular and optimizable
    while the minimum eigenvalue stays near zero. Robustness is regime-dependent; minimality is structure-relative.
Derived: test each member by removal and countermodel, not by cheapness or declaration. No source constructs an
explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP.
Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
