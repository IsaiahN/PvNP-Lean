from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a competing-constraints result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Falsifiability and demarcation originals (SEP Popper 2026 every test stops basic statement we decide accept if no decision test led nowhere basic statements conventionally accepted not justified; Lakatos 2026 negative heuristic forbids modus tollens hard core invent auxiliary hypotheses protective belt bears brunt adjusted replaced defend hardened core; SEP scientific method 2026 ad hoc modifications save theory immunizations Popper degrees testability 1985; underdetermination 2023 experiment teaches at least one error but where just what not tell; confirmation 2025 for any contingent h e exists k e HD confirms h k equals h implies e; falsifiability gatekeeping social processes decide legitimate; arXiv math 0702261 P not equal NP withdrawn flaw; arXiv 0806.2947 P equals NP paradox SAT NOT NP complete empty set)',
        'claim statable declared terms violable only if something not fixed declaration can make false auxiliary relocates violation claim violation set empty while bundle violable basic statements convention decide accepted result reversers immunized core falsifiability criterion excludes own practice convention fixes result computational analogues withdrawn paradox declarations filters',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; arXiv claims withdrawn paradox non certified',
        'a falsifiability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Conventionalism and ad hoc originals (Lakatos 2026 protective belt relocates not abolishes violability degenerating belt no novel content seat authored constant; SEP convention 2024 Poincare axioms neither synthetic a priori nor experimental facts conventions choice guided facts free avoiding contradiction Lewis alternative regularity R prime; Poincare 2026 apparent hypotheses definitions confused metric geometry principles mechanics immune experimental disconfirmation necessary preconditions; Duhem 2026 timid scientist safeguard fundamental hypotheses multiply corrections bolder change essential suppositions both logically permitted choice not evidence; underdetermination Quine web latitude choice; prediction accommodation 2022 Popper ad hoc introduced explain difficulty cannot tested independently saving phenomena adjustable any data; constructive empiricism van Fraassen empirical adequacy saves phenomena; Pich Santhanam A^{f s}_n anticheckers NP verifiable conditional EF not p bounded)',
        'reporting convention guided experience choice constrained non contradiction deciding convention choice after outcome insulated independent test belt absorbs refutation until nothing reaches core reversers belt absorbs every refutation convention after outcome saving phenomena no independent check; agent true flags for A and crossing downgraded conditional filters',
        'DOWNGRADED agent true flags: A SAT anticheckers and Boolean crossing conditional EF not p bounded feasible anticheckers no ground certified receipt; no unconditional ell-gap',
        'a conventionalism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Testable specification originals (Beer 1997 vacuity ACTL antecedent failure vacuous postcondition does not affect truth repair w phi counterexample nontrivial witness; howden oracle problem survey 2015 oracle expected behaviour separate seat automation modelling specs contracts metamorphic; Hoare logic 2019 partial correctness if terminates precondition then postcondition completeness fails true implications assertions need external ground consequence rule can weaken Q true; Meyer 1992 design by contract assertions oracle contract only debug release disabled cannot fail; test oracle 2026 method postconditions part SUT pseudo oracle same algorithm property implicit oracle controllability observability; vacuous truth all phones room on and off both true empty; QuickCheck 2000 falsifiable property external refuting atom generated counterexample shrink minimal; formal specification correct only with respect given spec abstraction to informal not amenable proof)',
        'checkable convention nonempty reachable domain genuine refuting atom checker outside artifact verdict not entailed syntax reversers vacuous pass Q weakened true universal empty checks compiled away oracle implementation pseudo oracle property encodes output no refuter possible',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; bounded model checking SAT as oracle not antichecker receipt',
        'a testable-specification result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Linguistic convention originals (Lewis 2026 convention regularity R alternative R prime almost no one conform both many natural alternatives truthfully L natural grammar default reverser reclassifies long sentence L star not L; SEP convention 2024 Poincare conventions alternatives not truth mere stipulation inference rule no truths passing trait useless behind lines; Quine 2023 no statement immune revision theory conformable every observation no sense world deviate clearly none; grammaticality 2026 Chomsky acceptable not grammatical grammatical yet infelicitous ungrammatical acceptable frequency judgment intuition theory dependent symbols not defined inconsistent prestige register participants ungrammatical rated good better; classical logic 2026 inclusive or truth functional not parentheses amphiboly excluded middle intuitionistic framework relative; linguistic prescription 2026 authority state military church standard AAVE demeaned descriptive contrast; truth table 2 to n rows double exponential 2 to 2 to n functions not suitable large inputs; GPT4 2505 metalinguistic reliability human ratings)',
        'convention makes deviation statable alternative R prime remains Chomsky grammatical unacceptable and amphiboly parses regression convention cannot derive rules reversers judgment error by theory tests prestige authority correct descriptive rule absorbs counterexample observation conformable theory natural grammar default',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; truth table enumeration only',
        'a linguistic-convention result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'a disagreement that does not shrink is a partition signal, split into independently checkable questions rather than search harder; conditional A only under NC1/feasible anticheckers'
new = 'a disagreement that does not shrink is a partition signal, split into independently checkable questions rather than search harder; + falsifiability/conventionalism/testable-specification/linguistic-convention: install what can be violated, a convention that decides its own outcome is an authored constant; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 146: install what can be violated (WATSON derived) (30 Nov 2026)
Fig 10 :14-19/:45-48 mined: a convention makes a defect statable and must not decide the outcome it reports.
Four differing rooms all close negative; one agent pair of true flags downgraded.
 - Falsifiability: an auxiliary relocates violation so the core is statable but unviolable; Popper's basic
   statements are conventionally accepted; withdrawn/paradox P-vs-NP claims are the same pattern at the complexity layer.
 - Conventionalism: a reporting convention is guided by experience; a belt absorbing every refutation turns it
   into a seat-authored constant.
 - Testable specifications: a checkable convention needs a reachable domain, a refuting atom, an external oracle,
   and a verdict not entailed by its syntax.
 - Linguistic convention: Lewis' alternative R' keeps deviation statable; prestige authority and observation-conformable
   rules define it away.
Derived: install what can be violated; a convention deciding its own outcome has stopped being a convention.
Flags downgraded to filters; reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 146 CLOSED with four WATSON-derived violable-convention rooms (falsifiability / conventionalism / testable specifications / linguistic convention):
  - FALSIFIABILITY: a claim is violable only if something not fixed by its declaration can make it false; the auxiliary
    hypothesis connects the core to observation while relocating every violation onto the belt (Lakatos). Popper's basic
    statements are conventionally accepted. The two arXiv P-vs-NP items (withdrawn; paradox-driven) are the same
    statable-but-unviolable pattern at the complexity layer, used as filters only.
  - CONVENTIONALISM: a reporting convention is guided by experience and constrained only by non-contradiction (Poincare);
    it decides the outcome when its choice alone fixes what counts as the result. Lakatos' belt relocates rather than removes
    violability until nothing can reach the core; Duhem's timid scientist multiplies corrections; "saving the phenomena"
    without an independent check is the authored constant. FLAG DOWNGRADE: the agent set constructs_set_A=true and
    crosses_to_P_vs_NP=true for Pich-Santhanam's A^{SAT_n,s}_n, but both are conditional on EF not p-bounded and feasible
    anticheckers with no ground-certified receipt; both DOWNGRADED to FILTERS under Fig 9 :60.
  - TESTABLE SPECIFICATIONS: a checkable convention needs a nonempty reachable domain (no antecedent failure/vacuous pass),
    a genuine refuting atom (violated postcondition, Q=false, property counterexample), a checker outside the artifact
    (oracle problem — method postconditions are part of the SUT), and a verdict not entailed by its syntax (Q weakened to
    true, universal over an empty domain, assertions compiled away in release, property encoding desired output are reversers).
  - LINGUISTIC CONVENTION: Lewis' alternative regularity R' keeps deviation statable; Chomsky's grammatical-but-unacceptable
    and logic's amphiboly parses do the same. Reversers deviant judgment reclassified as error by the very theory it tests,
    prestige convention fixing "correct" by authority, and a descriptive rule widened to fit every string (Quine's
    observation-conformable theory, Lewis' natural-grammar default).
Derived: install what can be violated; a convention that decides its own outcome has stopped being a convention and carries
only the seat's authority. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes
the ell-gap unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
