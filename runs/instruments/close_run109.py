from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a held-out-testing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Auditor rotation and independence rules originals (PCAOB 2011 concept release auditor term limits client pays auditor fundamental conflict no relevant empirical data directly on mandatory rotation inspection data no correlation tenure and comments new auditor seeking long term relationship less inclined to challenge management lowballing recoup over long period; SEC final rule 33-8183 five year time out fresh look three principles auditor cannot function as management audit own work serve as advocacy role; 17 CFR 210.2-01 four threat origins conflicting interest self review management role advocacy lead partner five years on five off other partners seven and two; Gipper Hail Leuz NBER 24018 no audit quality decline over tenure little fresh look benefit fees rise hours fall; AAA 2020 incoming partners shadow outgoing partners evidence inconsistent with material improvement more misstatements in first years after mandatory rotation; Bowlin Hobson Piercey Accounting Review rotation improves quality under honesty frame reverses under skeptical frame)',
        'rotation relocates correlation rather than replacing frame: client pays checker economic dependence lowballing future fee stream travel with engagement; self review reconstructed through handover files predecessor work and shadowing; familiarity can be epistemic capital whose loss degrades check; effect sign flips with checker honesty versus skepticism frame; captured regulator shares profession frame; only replacement checker external to origin would refresh',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; regulatory rulemaking and empirical audit quality documents only',
        'an auditor-rotation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Group sequential designs and interim analysis originals (Wald sequential probability ratio test alpha and beta decided beforehand thresholds fixed from them discrete crossing between samples; repeated analysis inflates type 1 error adjust alpha at each interim so overall rate preserved; Armitage McPherson Rowe original repeated significance problem Pocock OBrien Fleming Lan DeMets 1983 boundaries; Ciolino Kaizer Bonner 2023 overall type I inflated as more opportunities to make incorrect decision group sequential and alpha spending ways type I spent through trial OBrien Fleming spends very little early prespecification DRMB isolation blinding of interim results unblinded re-estimation can double alpha; Pocock equal per look spend 0.0294 two looks 0.0158 five looks number fixed at start adding look voids level; OBrien Fleming conservative early less stringent later requires prespecified looks and information fractions; DMC convenes predetermined intervals review unblinded results recommend continue or terminate leakage converts sealed budget to unbudgeted public contact; e-values e-processes nonnegative supermartingales valid under optional stopping and continuation even when stopping rule unknown analyst may not know rule)',
        'one familywise alpha budget pinned before any contact each look charges against it boundaries are charging schedules that convert unplanned contact into pre authorized contact; reversers unplanned looks off schedule spend unblinding and DMC leakage operational bias from unblinded adaptation unknown stopping rules; e-process is limiting case where budget survives optional stopping so shelf life belongs to p value accounting not evidence itself',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; transferable object is conserved budget over contacts',
        'a group-sequential result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Red teaming and adversarial evaluation originals (Nasr et al 2025 attacker moves second adaptive attacks bypass defenses static near zero ASR breaks above 90 percent human red teaming succeeded all evaluated cases empirical evaluations cannot prove defense robust only fail to prove broken; RobustBench 2021 standardized adversarial robustness benchmark external adaptive evaluations prevent overadaptation some attacks overfit defenses exact robust accuracy NP-hard even single layer networks; OpenAI 2025 external red teaming independent experts reduce real or perceived conflicts of interest point in time risks under assessed or no longer reflected in updated system; Shipley independence fresh perspective authors miss familiar assumptions gaps scoring from evaluator side; Miessler restricted red teams impotent false sense of security adversary emulation real TTPs efficacy measurement purple teaming temporary repair not permanent state; LevelBlue putting teams together does not guarantee improved security alerts as goals trade independence for learning speed; Canary Trap operational learning not dramatic story retesting because prior check decays)',
        'fresh eyes renew only if independent in composition access and scoring; reversers familiarity scripted tests scoring to known benchmark AutoAttack HarmBench AgentDojo attacker captured by defender through scope restriction and purple team convergence point in time staleness; result is defeater not proof',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness remark inside robustness benchmark not a crossing',
        'a red-teaming result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Sortition and rotating panels originals (sortition lottery pool defined before random selection eligible volunteers education experience screened election previous round population at large; Athenian self selection dokimasia annual terms no repeat rule euthyna widely distributed power makes organized fraud impossible participation open free adult male citizens no more than 30 percent of adult population; citizens assembly two stage lottery 10000 to 30000 invitations equal chance second lottery only responders stratification status gender age geography socioeconomic regular turnover avoids in groups out groups capture private interests legislature set agenda before assemblies convened; deliberative poll balanced briefing materials public competing experts moderators AI moderators as effective; jury random from eligible databases identity cards licenses tax records non appearance up to one third impressed bystanders early sheriffs full randomisation 20th century; kleroterion coloured dice prefilled token rows empektes chosen by lot archon operated device pre 403 first come first served; jury selection scientific jury selection voir dire peremptory strikes death qualification jury packing 85 percent cases won or lost at selection; participation bias Groves R squared 0.11 literary digest frame and non response)',
        'lottery draw unauthored but frame authored by whoever defines eligibility self selection non response reauthor pool post draw editing by adversaries voir dire peremptory death qualification facilitator agenda briefing authorship rotation decay in permanent panels; one off sortition unauthored checker set at instant rotating panels sequence of unauthored sets defeating durable capture but re opening frame authorship at every redraw',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no complexity receipt',
        'a sortition result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'ignorance load-bearing, read-edge silent; conditional A only under NC1/feasible anticheckers;'
new = 'ignorance load-bearing, read-edge silent; + auditor-rotation/group-sequential/red-team/sortition; rotation relocates correlation, only replacement refreshes; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 109: independence renewal versus rotation (WATSON derived) (2026-11-29)

Governing line Fig 10 :80-81 re-opened verbatim: frames renewed by separate experience can be
maintained; frames whose correlation is fixed at origin can only be rotated, replacement is the
only refresh. Four differing rooms instantiate the shape; all close negative.
 - Auditor rotation: client pays checker, handover files and shadowing relocate correlation; no
   tenure decay to cure, no fresh-look gain; effect sign flips with honesty versus skepticism frame.
 - Group sequential: one familywise alpha budget fixed before contact, each look charges; e-processes
   are the limiting case where budget survives optional stopping.
 - Red teaming: fresh eyes renew only if independent in composition, access and scoring; result is
   a defeater not a proof; overadaptation to AutoAttack and purple-team convergence are reversers.
 - Sortition: lottery draw unauthored but sampling frame authored; non-response and voir dire
   re-author the checker; rotation decays into standing self-authoring panel unless redraw is real.
Derived: rotation is a permutation of checkers inside one correlation class; only replacement by a
checker external to the origin would refresh the frame. No crossing. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 109 CLOSED with four WATSON-derived renewal/rotation rooms (auditor rotation / group sequential / red team / sortition):
  - AUDITOR ROTATION: the checking frame has correlation fixed at origin (client pays auditor,
    handover files, incoming-outgoing shadowing). PCAOB concedes little relevant empirical data,
    no tenure-comment correlation, lowballing recreates economic dependence at every term. Gipper
    Hail Leuz find no tenure decline and no fresh-look benefit while fees rise and hours fall; AAA
    finds misstatements more likely in first years after rotation; Bowlin et al show rotation effect
    flips sign with honesty versus skepticism frame. Rotation relocates correlation; only replacement
    by a checker external to the client-pays origin would refresh.
  - GROUP SEQUENTIAL: familywise alpha budget pinned before any look, each interim look charges;
    Pocock even spend, OBrien Fleming early protection, Lan DeMets information-fraction scheduling;
    reversers unplanned looks, DMC leakage, unblinded re-estimation doubling alpha, unknown stopping
    rules; e-processes preserve the budget under optional stopping even with unknown rule, so the
    shelf life belongs to p-value accounting rather than evidence.
  - RED TEAMING: fresh eyes renew only if independent in composition, access and scoring; near zero
    static ASR above 90 percent under adaptive attackers; human red teaming succeeded in all cases;
    field states its own result: empirical evaluation cannot prove a defense robust, only fail to
    prove it broken. Reversers familiarity, scripted tests, scoring to known benchmark, scope
    restriction, purple-team convergence, point-in-time staleness.
  - SORTITION: lottery draw unauthored but pool authored before selection; two-stage assembly
    non-response re-authors; Athenian 30 percent citizen frame; voir dire and peremptory strikes
    edit the drawn checker; rotation defeats durable capture only if redraw real and roster
    habitat-wide, otherwise standing self-authoring panel.
Derived under Fig 10 :80-81: rotation is a permutation of checkers inside one correlation class;
only replacement (an explicit NP-verifiable antichecker set A over SAT truth tables with a realized
ell-gap) would refresh the frame. None of the four supplies one. No P vs NP claim.
All reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four
open premises, no receipt.
""", encoding='utf-8')
print('record appended')
