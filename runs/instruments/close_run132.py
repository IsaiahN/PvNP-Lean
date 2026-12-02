from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a connectives-scope result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Situated extended cognition and affordances originals (Clark Chalmers 1998 extended mind parity principle all components active causal role remove external component competence drops as removing brain cognitive processes not all in head evolution favored on board capacities geared parasitizing local environment to reduce memory load transform computational problems; Gibson 1977 affordances what environment offers animal refers both environment animal complementarity objectively measurable ambient light body scaled invariants; Suchman 1987 plans situated actions plans projective retrospective accounts located larger practical activity not axiomatic theories; Hutchins 1995 cognition in wild environments artificial through and through humans create cognitive powers creating environments local person tool systems radically different properties group not predictable individuals; SEP embodied cognition 2021 rev 2026 constituent versus tool distinction; Aeon parity what object does not where located removing elderly from home brain surgery scale Feynman I actually did work on paper)',
        'capability property agent and habitat remove contact lose machinery not convenience factoring environment out produces redundant term mis sized unit lost shaping history collapsed affordance scaffold reclassified tool improvement not changing contact changes nothing; reversers skull bound cognition observer authored affordance scaffold removed after learning',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; cognitive analogies filters',
        'a situated-cognition result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Ecological rationality originals (SEP bounded rationality 2024 heuristic structural bias well suited task environment advantage not liability Simon scissors bias variance less is more take the best pre sorts cue validities cost exogenous; Brighton Gigerenzer 2012 homo heuristicus answer not in heuristic alone match heuristic environment rationality ecological not logical total error bias squared variance noise sparse noisy favor biased specialized heuristics agent side ordering cues conditional validity made take the best worse recognition validity alpha 0.86 population 89 percent reliance versus alpha 0.51 distance Interlaken 54 percent; Gigerenzer 2008 adaptive toolbox descriptive ecological rationality prescriptive environments success failure; Goldstein Gigerenzer 2002 recognition heuristic less is more conditions environmental; Gigerenzer Brighton 2009 biased minds efficient robust uncertainty; Wikipedia ecological rationality Bayesian network inference NP hard motivation filter; free energy heuristics 2606.15877 longer chain of thought degrades high meta uncertainty 17.3 point drop regime dependent; QuickCent 2303.00927 validity from topological invariance habitat enumeration)',
        'validity heuristic plus habitat not agent alone enumerate contact cascade cue validities dependencies dominance noise sample recognition validity habitat fixes payoff less is more adding knowledge reduces accuracy agent side repair degrades; reversers same heuristic wrong habitat same bias swapped habitat post hoc ecological rationale just so',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP hard Bayesian nets motivation filter only',
        'an ecological-rationality result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Morphological computation originals (Cayley 1799 first separate forces keep aircraft air engraving first fixed wing drawing factors flapping into lift thrust control Wright museum; Muller Hoffmann 2017 morphological computation question not whether offloaded but extent body facilitates cognition control orchestration most morphology facilitation not computation reservoir computing rare; McGeer passive dynamic walker analogy powered flight unpowered uncontrolled gliders first walker works right stairs right initial conditions; Nakajima 1406.4929 body environment interaction underwater implements fading memory damping slow relaxation controller static linear readout; soft arm reservoir 2013 motor program embedded neuromuscular no continuous central control; Nature srep10487 controlled comparison body vs linear regression vs LESN capability coupled system; Wang 2510.24692 computing does not exist without encoding decoding programming excludes responsive materials; Baldini 2022 reservoir state depends environment environment input channel)',
        'lift move factors contact forces from agent motion makes tractable measurable subproblems habitat does temporal work memory nonlinearity collision stability energy body plus medium controller knee stop or static readout; reversers controller improved in isolation morphology works one habitat only lift move factoring wrong thing counting facilitation as computation responsive materials without encoding decoding diagnostic hold morphology habitat fixed improve controller alone',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reservoir parity tasks finite memory not NP verifiers',
        'a morphological-computation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Microbiome and introduced species substitution originals (Ridaura 2013 cultured gut microbiota twins discordant obesity modulate adiposity mice rescue correlated invasion Bacteroidetes Ln into Ob diet dependent invasiveness adiposity community context; Aggarwala 2021 FMT strain quantification 80 percent recipient pre FMT strains eliminated post FMT persisted 5 years 79.6 donor 8.9 recipient 11.5 non donor non recipient environmentally acquired; SynCom 2023 composition differs initially designed owing host specific microenvironment engraftment essential determinant often afterthought; cane toads Australia 1935 invaded 1.2 million km2 carrion removal 52 percent decrease brush turkeys 61 percent increase; Dlugosch 2015 vacant niche resident competitor decline opens water introduced plants evolve increased resource use; FDA 2019 FMT ESBL E coli two immunocompromised one died donor stool not tested; Schmidt 2022 recipient factors donor recipient complementarity dominate 41.5 percent novel strains colonization independent clinical outcome; Fig 11 isolation substitution not removal test harness substituted habitat synthetic solve proves wiring never capability introduction available exclusion not)',
        'two silent failure modes what failed to reproduce donor diet competitors and what brought with you hitchhiking ESBL environmental strains invader engraftment not identity stable detection not reproduction recipient ground changed 80 percent displacement 41.5 novel; reversers donor condition not reproduced hitchhiking organism transfer changes recipient ground engraftment treated identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; synthetic solve proves wiring never capability applies to imported closures',
        'a microbiome-substitution result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'the bond is the unrecorded half, same ingredients under different typed relations are different substances, arrangement priced by MDL; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'the bond is the unrecorded half, same ingredients under different typed relations are different substances, arrangement priced by MDL; + situated-cognition/ecological-rationality/morphological-computation/microbiome: capability is agent-and-habitat, habitat enumerated not composed, introduce never subtract, synthetic solve proves wiring never capability; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 132: capability is agent-and-habitat (WATSON derived) (2026-11-29)
Fig 11 mined for the first time: capability is a property of agent-and-habitat; the habitat is
enumerated by contact cascade, never composed; introduce, never subtract. Four differing rooms all
close negative.
 - Situated cognition: parity principle and affordance complementarity; removing contact removes
   machinery, not a convenience.
 - Ecological rationality: validity is heuristic-plus-habitat; less-is-more; agent-side upgrades
   can reduce accuracy; post-hoc ecological rationale is a just-so story.
 - Morphological computation: Cayley's 1799 lift move; body plus medium do the temporal work;
   controller improved in isolation cannot create capability.
 - Microbiome substitution: what you failed to reproduce and what you brought with you; engraftment
   is not identity; a synthetic solve proves wiring and never capability.
Derived: improvement that does not change contact changes nothing; a test harness is a substituted
habitat. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 132 CLOSED with four WATSON-derived habitat rooms (situated cognition / ecological rationality / morphological computation / microbiome substitution):
  - SITUATED COGNITION: Clark-Chalmers parity principle — remove the external component and competence
    drops as if part of the brain were removed. Gibson's affordance is animal-environment complementarity,
    not an observer projection. Hutchins: humans create cognitive powers by creating their environments;
    group properties are not predictable from individuals. Reversers skull-bound cognition, observer-authored
    affordance, a constituent scaffold reclassified as a removable tool.
  - ECOLOGICAL RATIONALITY: "the answer is not in the heuristic alone, but in the match between a heuristic
    and its environment." Recognition validity alpha 0.86 vs 0.51 flips the same rule from accurate to chance;
    less-is-more means adding knowledge can reduce accuracy; the agent-side conditional-validity upgrade made
    take-the-best worse. Reversers wrong habitat, swapped habitat, post-hoc just-so ecological rationale.
  - MORPHOLOGICAL COMPUTATION: Cayley 1799 factored flapping into lift/thrust/control. The passive walker
    works only on the right stairs with the right initial conditions; the soft arm's fading memory is the
    underwater damping with a single static linear readout. Reversers controller improved in isolation,
    habitat-specific morphology, wrong-factor lift move (facilitation called computation; responsive
    materials without encoding/decoding/programming).
  - MICROBIOME SUBSTITUTION: the two silent failure modes have receipts — what was not reproduced (diet,
    competitors) and what came along (ESBL E. coli with a death, environmental strains). Engraftment is not
    identity: 79.6% donor / 8.9% recipient / 11.5% hitchhikers, 80% resident displacement, 41.5% novel strains.
    Fig 11: isolation is substitution, not removal; introduce, never subtract; a test harness is a substituted
    habitat and a synthetic solve proves wiring and never capability.
Derived: capability is agent-and-habitat; improvement that does not change contact changes nothing. This is
the figure's reading of the early user correction about strata and actors. No source constructs an explicit
NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP.
Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
