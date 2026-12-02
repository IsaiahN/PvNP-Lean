from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an average-case-connections result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Reflection principles and consistency strength originals (Godel second theorem consistency cannot be proved in F itself Q PRA reflection F proves Prov_F(A) implies A iff F proves A; Lob theorem □(□P to P) to □P reflexivity reverser; provability logic GL Solovay completeness truth versus provability metaframe sees truth frame cannot internalize; Gentzen consistency of PA from PRA plus quantifier free transfinite induction to epsilon_0 incomparable theories; ordinal analysis PA epsilon_0 Gamma_0 Bachmann Howard larger ordinal proves smaller consistent; conservative extension definitional Pi conservative ACA0 over PA NBG over ZFC WKL0 Pi11 conservative RCA0 buys no consistency; Hilbert program non conservativity Smorynski real sentences ideal proves; Godel speedup provable proof length gaps S_n to S_n+1 k greater f(l))',
        'grounding a premise from outside is never free G2 recurses one level up Lob blocks reflexivity Con(F) non conservative new theorem ordinal and Turing progressions only defer grounding conservative extensions buy no new base truth base frame pinned by weakest theory encoding its own syntax',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Godel speedup is proof length inside arithmetic not advice gap',
        'a reflection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Self-provability and feasible provability originals (Pich Santhanam ECCC TR23-199 witnessing formulas w^k_n(f) SAT_n(x,y) implies SAT_n(x,C(x)) OR f verifiably refutes EF augmented with w axioms not p bounded implies SAT needs superpolynomial circuits self provability of upper bounds; self provable upper bound plus consistency of negation implies negation unconditionally; ECCC TR24-083 IS1_2 proves neither coNSIZE n^k lower bound nor upper bound NP subset coNSIZE n^k both blocked; KPT and Buss witnessing forall exists forall quantifier shape forces T terms p time functions Cook translation to p size EF proofs; CSH^a_b provable in T2_2 but T1_2 provability buys P^NP outside n^{1+eps}; LEARN uniformity Student Teacher EQ games unify unprovability VPV1 V1 APC1; Lipton Young antichecker A^{f,s}_n poly(s) size nonuniform not NP verifiable; Witnessing Hypothesis uniformity conjecture strength preserving; Pich Santhanam barrier generic Cook Reckhow CC PC implies NEXP not subset P/poly)',
        'frame proves own upper bound by tautological witnessing axiom flattened into EF no ascent to stronger theory but axiom sound only under upper bound being proved circular benign implication not proof from nothing witness quantifier shape pins what frame can assert truth pins provability only through extra structure OWF hard E dWPHP MinMax anticheckers self provability is UB true implies UB feasibly provable not a proof of UB',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap unconditionally; no Boolean crossing; every separation conditional on witness protocols OWFs',
        'a self-provability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Reverse mathematics and strength of theorems originals (Simpson Big Five RCA0 WKL0 ACA0 ATR0 Pi11 CA0 necessity by reversal T implies S over base B normally RCA0 Ramsey theorem for infinite graphs outside Big Five; SEP model dependence omega models share naturals differ second order part REC ARITH non implication needs a model; bounded arithmetic proper home PV PV1 S_i^2 provably total iff complexity class NP equals Sigma1b Buss witnessing extracts p time; Cook Reckhow p bounded proof system for TAUT iff NP=coNP not P vs NP p boundedness open; SRT22 does not imply RT22 even in omega models; reduction games provability compactness purely proof-theoretic implication no uniform computational extraction; APX1 theory 2026 minimal proof theoretic strength unprovability of complexity conjectures)',
        'necessity relative to base and coding P vs NP is first order arithmetical invariant across omega models so no set existence reversal in RCA0 reversals separate by second order part; proper treatment conditional provability in bounded arithmetic and proof size lower bounds not axiom necessity; proof theoretic strength and computational content are different axes',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; RM cannot determine necessity for P vs NP structurally',
        'a reverse-mathematics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Complexity independence and unprovability originals (Meta Mathematics of Computational Complexity ECCC TR25-041 consistency of P not equal NP with PV1 conditional on unprovability of circuit lower bounds truth table prefix via dWPHP nonstandard model so strong complexity indistinguishable from standard; S Aaronson Is P Versus NP Formally Independent oracle independence Hartmanis Hopcroft Kurtz ODonnell Royer computable oracle P^O vs NP^O independent of ZF separated only at lengths f(1) f(2) not ZF provably total; weak theory independence DeMillo Lipton Sazanov natural proofs KOR BDH barrier; Ben David Halevi 1992 independence from PA implies extremely close to polynomial deterministic time DTIME n^{log star n} on infinitely many huge intervals explicit language example; ECCC TR16-071 for every k language L in P consistent with Cook PV that L not in SIZE n^k nonconstructive; ECCC TR21-095 PV APC1 consistent with uniformly hard but io P/poly easy; Shoenfield absoluteness forcing cannot decide arithmetical Pi2; oracle independence blocks relativizing proofs only IP=PSPACE nonrelativizes; stronger axioms PA1 with all true Pi1 would imply truth of P not equal NP if independent)',
        'independence always relative to a theory settles that T proves neither formalized statement nor negation unprovability is consistency of negation nonstandard model existence it changes feasible to prove not Boolean truth extracted content often says NP extremely close to P on huge intervals ell gap; does not settle standard model Pi2 truth no explicit hard SAT family no atom far away relativization cuts both ways stronger axioms may decide',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap construction; no Boolean crossing; independence is a report not a verdict',
        'an independence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'carrying operators exist only conditionally; conditional A only under NC1/feasible anticheckers;'
new = 'carrying operators exist only conditionally; + reflection/self-provability/reverse-math/independence; grounding from outside never free, wrong frame for necessity; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 113: four premise-grounding rooms (WATSON derived) (2026-11-29)

Governing lines Fig 8 :34/:37/:40-43 re-opened: a frame cannot reach its own metaframe or certify
its own limit; these prove the metaframe underivable, not that any atom is far away. Derived shape:
what could ground a premise from outside a frame that cannot certify its own limit. Four rooms, all
close negative.
 - Reflection/consistency: grounding is never free (G2 recurses, Lob blocks reflexivity, Con(F)
   non-conservative, ordinal progressions defer); conservative extensions buy no new base truth.
 - Self-provability: a witnessing axiom flattened into EF internalizes the upper bound, but is sound
   only under the bound it proves; antichhecker set remains nonuniform; every separation conditional.
 - Reverse mathematics: P vs NP is first-order and omega-model-invariant, so no set-existence
   reversal exists; necessity is the wrong frame; proof strength not computational content.
 - Independence: relative to a theory, changes feasible-to-prove not Boolean truth; extracted content
   often says NP near P on huge intervals; Shoenfield and relativization reversers.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 113 CLOSED with four WATSON-derived premise-grounding rooms (reflection / self-provability / reverse math / independence):
  - REFLECTION: grounding from outside is never free. G2 recurses one level up; Lob blocks reflexivity
    (soundness premise provable only where sentence already was); Con(F) is a non-conservative new
    base theorem; ordinal/Turing progressions defer grounding. Gentzen buys Con(PA) with epsilon_0
    induction PA cannot formalize; conservative extensions buy no new base truth.
  - SELF-PROVABILITY: Pich-Santhanam witnessing formulas flatten reflection into a tautological EF
    axiom, internalizing the upper bound in the same system, but sound only under the bound being
    proved (circular-but-benign implication, not proof from nothing). forall-exists-forall quantifier
    shape pins KPT/Buss witnesses to p-time T-terms. Lipton-Young antichecker set nonuniform and not
    NP-verifiable; feasible anticheckers remain open; every P not equal NP conditional.
  - REVERSE MATHEMATICS: necessity is relative to base and coding. P vs NP is first-order and
    omega-model-invariant, so it has no set-existence reversal in RCA0; reversals separate by
    second-order part. Proper home is bounded arithmetic and proof-size lower bounds, not axiom
    necessity; proof-theoretic strength distinct from computational content.
  - INDEPENDENCE: relative to a theory; unprovability is consistency of negation (nonstandard model).
    Changes feasible-to-prove, not Boolean truth. Ben-David-Halevi: current-technique independence
    implies SAT almost polynomial on huge intervals (ell-gap). Shoenfield absoluteness and
    relativization reversers; stronger axioms or nonrelativizing proofs may still decide the Pi2 question.
Derived: grounding from outside is never free, and necessity is the wrong frame for P vs NP. No source
constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap
unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle
unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
