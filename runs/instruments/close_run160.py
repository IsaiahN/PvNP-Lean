from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a differential-privacy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Logical negation price originals (SEP negation 2015 rev 2025 prototypical use denial directed proposition already discourse model paradox negative judgment scope neg raising operand choice unpriced; SEP intuitionistic classical minus excluded middle A or not A double negation elimination not hold reductio only proves negative negation intro ex falso distinct rules LEM DNE bought postulates; SEP paraconsistent explosion ECQ any A not A entails B non explosive challenge many valued b negates b designated no single free negation; SEP substructural economic metaphor pay A receive B pay B receive C ambient sequent structure multiple consequents cut weakening contraction price open; SEP relevance negation true at world a iff A false at a star variable sharing cut restrictions; negation as failure base extension 2210.05336 denial failure find proof assertion denial prime concepts; minimum model semantics cs 0306017 negation reflection about Zero step toward Zero uncountable ordered truth domain transfinite iteration not free; ECCC TR23-199 feasible anticheckers conditional)',
        'negation refusal claim not absence subtraction cannot say arrangement wrong only accumulate price open atom slot nothing choice what negate DNE LEM explosion bought postulates operand structural cost reversers negation just absence rule predecides outcome zero price hides operand',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; anticheckers conditional filters',
        'a logical-negation-price result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Detection limits originals (Altman Bland BMJ 1995 absence evidence not evidence absence non significance low power uninformative; replication null 2024 non significance both studies does not ensure evidence absence replication success achieved small samples equivalence tests Bayes factors; Harvey analytical chemistry detection limit detect analyte only half time at IUPAC DL failing detect not mean absent DL significance threshold blank distribution not boundary; IUPAC Gold Book x L equals blank mean plus k blank standard deviation chosen confidence factor budget alpha beta resolution; ITRC nondetects technically impossible confirm complete absence no standard censoring practice substitution magnitudes depend lab censoring limits not true concentrations; Antweiler Taylor 2008 left censored high censoring above 70 percent no technique good summary estimates; Rosenthal 1979 file drawer 5 percent positive published 95 percent nonsignificant filed; Sparks 2009 37 of 38 FDA positive published negative 22 not published)',
        'nondetect silence indexed instrument resolution depth genuine absence look same IUPAC threshold authored blank 50 percent type II failure reject not accept detection limit budget filter not verdict reversers nondetect proof absence limit authored samples screened null published verified absence',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; statistics filters',
        'a detection-limits result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Refusal seats originals (SEP informed consent veto power single nonexpert even against many experts fraudulent presume consent silence not consent; SEP legal rights Hohfeld privilege positive liberty act negative liberty omit no claim against negative right forbids actions leaves options open; Tsebelis veto players 2002 stop change status quo changes only weakly preferred all veto players absence universal assent status quo accumulates; SEP Popper verification falsification asymmetry universal proposition cannot verify single counterinstance falsifies; zero knowledge GMR 1985 verifier learns nothing truth simulator transcript non access witness soundness; Denis Hebiri Zaoui 2020 regression reject option abstain threshold conditional variance rejection rate fixed optimal rule price threshold coverage; Pich Santhanam anticheckers conditional)',
        'system cannot refuse only accumulate subtraction records absent operand cannot deny arrangement reach falls refutation removes standing not term refusal seat arranged not judged unauthored pool declared stake verifier non authorship veto blocks not authors abstention third output open price scope reversers veto scope authored vetoed party refusal decides outcome abstention as assent',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional anticheckers filters',
        'a refusal-seats result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Proof of absence originals (Pich Santhanam ECCC TR23-199 set A nonuniform Lipton Young antichecker poly s over formula inputs feasible NP verifiable A assumption Theorem 3 S1 2 proves p time f outputs A satisfying assignments feasibility open all separations conditional; ECCC abstract provability positive answer implies connections not produce; JACM 73 2 2026 general implication yields NEXP not in P poly not Boolean separation authors do not settle; STOC 2021 strong co nondeterministic lower bounds PV1 cannot prove inapproximability unconditional unprovability about theory not Boolean separation barriers relativization natural proofs algebrization; hardness magnification 2019 gap MKtP MCSP truth tables as inputs P not NP consequence antecedent gated; No Certificate Alignment 2603.08761 measurement proof distinction no finite evidence certify unbounded domain query free gap width at least 1 over n plus 1 miss rate f 0.04 f 0.06 identical queried; SEP Godel G F mechanically produced frame relative extension axiom proves it not not found; certificates data structures 1404.5743 cell probes uniquely identify answer lower bound certificate implies deterministic lower bound)',
        'absence claim witness iff checkable object quantified whole frame names frame budget filter reports queried p searched 2 k found nothing from inside indistinguishable Fig 6 27 reversers budget silence absence impossibility assumed object conditional implication receipt dropping antecedent infinitely many to all n',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional implications and frame relative absence filters',
        'a proof-of-absence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'bring a characterised residual never the source, only methods cross up and head starts down, inversion of the residual to its source is the reverser; conditional A only under NC1/feasible anticheckers'
new = 'bring a characterised residual never the source, only methods cross up and head starts down, inversion of the residual to its source is the reverser; + logical-negation-price/detection-limits/refusal-seats/proof-of-absence: negation is refusal of a claim with open operand price, a nondetect is silence indexed to instrument resolution, a veto blocks rather than authors, budget silence is never a witness of absence; at stratum C instruments are too weak to detect continued recursion; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 160: the open price of refusal, and the missing instrument at C (30 Nov 2026)
Fig 1 :70-78 and the stratum-C instrument assumption mined together. Four differing rooms all close negative.
 - Logical negation: ¬ is refusal of a claim, not subtraction; the price is the open choice of what to negate;
   DNE/LEM/explosion are bought postulates. Reversers negation as absence, predeciding rule, zero-price claim.
 - Detection limits: a nondetect is silence indexed to instrument resolution (50% type-II error at the DL);
   failure to reject is not acceptance. Reversers nondetect as absence, limit authored from screened samples.
 - Refusal seats: a veto blocks rather than authors, silence is not assent, and the price is open scope choice.
 - Proof of absence: an absence claim is a witness only when checkable, whole-frame and frame-relative;
   budget silence is never a witness. Reversers budget silence as absence, impossibility assuming its object.
Derived: at C the instrument of refusal is missing, so silence stays a filter, never a verdict. Reversers named;
none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 160 CLOSED with four WATSON-derived refusal rooms (logical negation price / detection limits / refusal seats / proof of absence):
  - LOGICAL NEGATION: negation is a refusal directed at a claim already in the discourse, not subtraction of an
    operand (SEP negation; the paradox of negative judgment). A vocabulary with − but without ¬ can say a part
    is missing, not that an arrangement is wrong, so it only accumulates. The price is open — an atom slot,
    nothing, or the choice of what to negate — and DNE, LEM and explosion are bought postulates, not free.
    Reversers ¬ as mere absence, a rule predeciding what it refuses, and a zero price hiding the operand cost.
  - DETECTION LIMITS: a nondetect is silence whose meaning is indexed to the instrument's resolution — IUPAC
    builds the threshold from the blank (x_L = blank mean + k s_blank), and at the detection limit the type-II
    error is 50 percent. Failure to reject is not acceptance; a detection limit is a budget filter, not a verdict.
    Reversers nondetect as proof of absence, a limit authored from the samples it screens, and a null published
    as verified absence (file drawer, non-significance-as-replication-success).
  - REFUSAL SEATS: a veto's currency is blocking change, not authoring the outcome (Tsebelis; Hohfeld's negative
    right). A refutation removes a term's standing to be composed over, so reach falls while the record only grows.
    The seat is arranged, not judged — unauthored pool before selection, declared stake, verifier that transmits
    verdicts and issues none. Reversers a veto whose scope is authored by the party it vetoes, a refusal that
    decides rather than blocks, and abstention treated as assent (informed consent: silence is not consent).
  - PROOF OF ABSENCE: an absence claim is a witness only when it is a checkable object, quantified over the whole
    frame, and names its frame (Gödel's mechanically produced G_F; Lipton-Young anticheckers; certificate-probe
    sets). A search reporting 'queried p, searched 2^k, found nothing' is budget silence (Fig 8 :39). From inside,
    the two are indistinguishable (Fig 6 :27). Reversers budget silence as absence, impossibility assuming its
    object, and conditional implication as receipt (dropping the antecedent, or 'infinitely many n' to 'all n').
USER ASSUMPTION HONOURED: at stratum C the instruments are too weak to detect continued recursion; silence there
  is not a verdict, and the recursion's continuation is neither affirmed nor denied (Fig 6 :27, Fig 8 :39, :49-51).
Derived: the missing instrument at C is an instrument of refusal; a verdict needs a witness, and a filter can never
hand one over. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
