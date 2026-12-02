from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a reflection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Pre-committed predictions and falsifiers written before the run originals (prediction scoring of data driven discoveries publicly recorded predictions scored by continuous loss residual; preregistration specificity exhaustive explicitly no deviation scores of 3 rare; proper scoring rules elicit true belief but performative predictions can influence outcome Oesterheld 2023; preregistration may increase commitment bias deterring criticism Springer 2025; preregistration in practice beneficial power impact but no robust evidence prevents p hacking and HARKing; axiomatic scoring rule markets only elicitable properties can be bound variance cannot; proper scoring rules for forecast evaluation 2026; blinded analyses break feedback loop mask penetrable Rosenthal expectancy)',
        'writing the expected answer down binds shape content time before run scoring rule and exhaustive no deviation making the preference a refusable term with a residual that can persist and stay flat; reverser dominant flattering or performative prediction the bound term accrues favorable residual and is confirmed not refuted amplified by post hoc revision unbound preferences and failure to check written against realized',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; a discipline not a branch frame cannot certify own completeness',
        'a precommitted-prediction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Negative controls and placebo tests originals (Lipsitch 2010 negative control reproduces condition that cannot involve hypothesized causal mechanism but very likely involves same bias sources U comparability sensitive but blunt tool; negative control outcomes in randomized trials 2016 placebo group negative control exposure NCO impossible by mechanism detect presence not magnitude; Brief Report 2016 structural definition weak control cherry picking prespecification and complete reporting cannot in general determine direction or magnitude; selective review 2020 known null effects irrelevance comparability adequate power validation criteria double NC for magnitude only under extra assumptions positivity completeness equiconfounding; prespecified falsification end points JAMA 2013 record all analyses many false relationships caution warranted; synthetic control refined placebo tests in time and space pre intervention gap pinned zero poor pre treatment fit produces large placebo gaps by construction small N p values coarse 1/N; Crumple crash tests AI agents Tether 2026 negative scenarios bound in advance must not happen checked by gate from rules and live facts not agent claims)',
        'term bound in advance to known null value A to N zero pre intervention gap zero if it moves the frames direction is refused even when primary estimate numerically unchanged mechanism removed bias retained; null is only no empirical evidence reversers second path exclusion violation weak comparability cherry picking and direction not identified without extra assumptions',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Crumple Tether site no complexity construction',
        'a negative-control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Specification curves and researcher degrees of freedom originals (Simonsohn specification curve analysis 2020 set of theoretically justified statistically valid non redundant specifications display graphically joint inference across all; multiverse analysis enumerates decision space outcome spectrum garden of forking paths latent multiplicity even one experiment; when is p hacking detectable 2026 distance between smoothed empirical t curve and set of possible honest distributions projection test alibi characterization some selection observationally equivalent to honest reporting; Breznau 2022 73 teams same data more than 95 percent variance unexplained after coding all decisions; specr vignette defensible set boundary expert judgment non equivalent specs explode multiverse non homogeneous misleading outcome reporting bias selection model 2024)',
        'enumerating defensible set converts arbitrary selection into visible noise preference becomes position in distribution median sign share aggregated Z and covariation with decisions distribution itself carries preference rather than eliminating it; reversers boundary of defensible set is judgment preference migrates to membership rule selective reporting of curve correlated specs masquerade independent robustness',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; honest t curve set in Hilbert space not finite witness set',
        'a specification-curve result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Intention to treat and outcome switching originals (ITT survey BMJ 1999 two purposes maintain treatment groups similar apart from random variation feature lost if not analyzed as randomized; CONSORT 2010 item 16 replaced misused term by explicit request retaining participants in original assigned groups item 6 changes to prespecified outcomes; outcome reporting bias BMJ 2010 flips 19 percent significant meta analyses to non significant selective reporting in outcome subgroup per protocol not ITT; systematic review 2008 40 to 62 percent studies changed introduced or omitted primary outcome significant outcomes 2.2 to 4.7 higher odds full reporting; COMET handbook core outcome sets minimum standardized collection; outcome prespecification detail Kahan Jairath 2018 eight permutations one outcome OR 0.23 to 0.94 p less than 0.001 to 0.89; ICH E9 R1 2025 while on treatment hypothetical principal stratum use post randomization outcomes to exclude participants and do not preserve randomization; Wikipedia ITT all randomized analyzed regardless of dose completion per protocol as treated escape hatches refused)',
        'ITT pins who is analyzed to original random assignment so frame cannot re aim after results preserving randomization unbiased pragmatic treatment policy effect; reversers noncompliance crossover post randomization exclusion intercurrent event estimands missing outcomes outcome switching estimand definition drift partial binding pins assignment not outcome frame must pair with prespecification core outcome sets registration',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ORBIT A-I empirical risk categories not complexity checks',
        'an intention-to-treat result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'grounding from outside never free, wrong frame for necessity; conditional A only under NC1/feasible anticheckers;'
new = 'grounding from outside never free, wrong frame for necessity; + precommitted-prediction/negative-control/specification-curve/ITT; preference bound as term then migrates to set boundary; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 114: four direction-binding rooms (WATSON derived) (2026-11-29)

Governing lines Fig 5 :61-68 re-opened verbatim: the sought-for shape is a preference, not a term;
the remedy is to write it down before the run and let it accrue a residual. Four differing rooms
instantiate the binding; all close negative, and each shows the preference migrating rather than
vanishing.
 - Pre-committed predictions: writing the shape down makes it refusable by a proper score, but a
   performative/flattering prediction makes the bound term accrue a favorable residual.
 - Negative controls: a term bound to a known null; if it moves, the frame's direction is refused.
   Detect presence not magnitude; reversers second path, weak control, post-hoc cherry-picking.
 - Specification curves: enumerating the defensible set makes preference a distribution term, but
   it migrates to the boundary of what counts as defensible.
 - Intention to treat: pins analysis to original assignment, refusing post-hoc re-aim; but it pins
   assignment not outcome frame, so estimand drift survives unless separately bound.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 114 CLOSED with four WATSON-derived direction-binding rooms (precommitted prediction / negative control / specification curve / ITT):
  - PRECOMMITTED PREDICTIONS: writing the expected answer down binds shape, time, scoring rule and
    exhaustive no-deviation, making the preference a refusable term with a residual. Dominant reverser
    is the flattering/performative prediction: the bound term accrues a favorable residual and is
    confirmed not refuted; amplified by post-hoc revision, unbound preferences, failure to check.
  - NEGATIVE CONTROLS: a term bound in advance to a known null (A->N=0, pre-intervention gap=0); if it
    moves, the frame's DIRECTION is refused even with the primary estimate unchanged. Detect presence
    not magnitude; a null is only no empirical evidence. Reversers second path, weak comparability,
    cherry-picking; direction not identified without extra assumptions. Crumple (Tether, 2026) applies
    the same shape to AI agents with must-not-happen negatives checked by a gate from rules and facts.
  - SPECIFICATION CURVES: enumerating the defensible set makes the estimate a distribution; preference
    becomes a position and covariation, but the distribution itself carries the preference rather than
    eliminating it. Reversers the boundary of defensible (preference migrates to membership rule),
    selective reporting of the curve, correlated specs as false independence.
  - ITT: pins who is analysed to original assignment, preserving randomization and refusing post-hoc
    re-aim. Reversers noncompliance, intercurrent-event estimands using post-randomisation outcomes,
    missing outcomes, outcome switching (40-62%), estimand drift (one outcome OR 0.23-0.94). Partial:
    pins assignment not outcome frame; must pair with prespecification, core outcome sets, registration.
Derived: binding a preference as a term works locally but the preference migrates to the choice of
set, estimand or control rather than disappearing — the direction check remains a seat office, not
something a frame completes for itself. No source constructs an explicit NP-verifiable antichecker
set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named;
none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
""", encoding='utf-8')
print('record appended')
