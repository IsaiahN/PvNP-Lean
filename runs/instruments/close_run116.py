from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an eligibility result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Inspector General and ombudsman offices originals (IG Act 1978 independent and objective units report to head of establishment no other officer supervision noninterference subpoena direct access semiannual public reports to Congress removal by President with reasons communicated; IG Reform Act 2008 written reasons 30 days before removal transfer budget transmitted through head with substantially inhibit comment separate counsel CIGIE Integrity Committee when objective internal investigation not feasible or may appear not objective; 2022 independence act substantive case specific reasons 30 days; 2025 dismissals court ruled unlawful but refused reinstatement because re firing after notice available; OIG political appointees selected partly by political relationships; ombudsman independence fairness effectiveness accountability funding by levy on scrutinised businesses over 99 percent recommendations accepted; profession authored standards self reported compliance)',
        'seat outside in mandate not in wiring reader subordinate to read IG reports to and supervised by head of audited establishment budget passes through that head 2025 notice protection bypassable ombudsman levy and acceptance metrics reward agreement partial counter constructions subpoena noninterference peer counsel integrity committee referral; an internal oversight office cannot be fully outside the slice it grades',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no complexity receipt',
        'an oversight-office result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Whistleblowing and protected disclosure originals (ORI good faith allegation reasonable person belief not motive purity reckless disregard willfulIgnorance disqualify investigation panel no personal or professional relationship conflict of interest; retaliation plausible link separate from truth of allegation; China India external channels preferred when retaliation fear higher company smaller whistleblower female; GAO 2026 serving as witness may reveal identity confidentiality structural device overbroad NDAs; systematic review 217 studies 289458 participants dispels disgruntled underperformer myth high performing committed; two sided reverser false bad faith reports real post hoc evidence highly susceptible to p hacking pre registered data management audit trails secure raw data; finance insiders information public cannot access power dependence retaliation dominant coalition answer)',
        'inside to outside crossing declare stake then test reading against ground not reporter reasonable belief standard retaliation scored separately channel function of retaliation fear and firm size not credibility disgruntled falsifiable empirical claim provenance legitimacy not correctness',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no receipt',
        'a whistleblowing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Judicial review and separation of powers originals (Federalist 78 neither FORCE nor WILL but merely judgment good behaviour tenure intermediate body between people and legislature least dangerous branch; Federalist 51 ambition counteract ambition interest of man connected with constitutional rights of place auxiliary precautions government must control itself minimal agency in appointing others; Marbury 1803 political questions outside court competence court determines bounds of own appellate jurisdiction self jurisdiction reverser; Loper Bright 2024 APA requires independent judgment may not defer simply because ambiguous Chevron overruled reading court would have reached best reading; Auer agency interpreting own regulation purest self jurisdiction Skidmore power to persuade lacking power to control; judicial independence relational captured rigged skewed when powerful actors impose preferences in disputes they have stake court curbing threats diminish institutional support strategic court exercises review less often insulation must be earned and re earned competence strongest defense)',
        'court outside graded slice when no stake or instrument in graded domain tenure salary insulation standard of review is the bond deference bonds checker inside checked slice independent judgment cuts bond reversers deference capture reputation court curbing self jurisdiction Marbury court fixes own authority and government obliged to control itself collapses antichecker into graded slice',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; game theoretic models not SAT sets',
        'a judicial-review result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Independent regulators and central bank independence originals (Barro Gordon 1983 rules discretion reputation repayment higher equilibrium money growth enforced commitments improve matters reputation only partial substitute weighted average discretionary when discount rate high; Rogoff 1985 optimal commit appoint banker not sharing social objective too large weight on inflation relative employment bounded declared parameter raises employment variance under large supply shocks; Alesina Summers 1993 political control high variable inflation no detected growth unemployment real rate effect sixteen OECD; Cukierman 1992 legal independence inverse inflation industrial not developing governor turnover better proxy de jure and de facto distinct; patent examiners revolving door grant more patents to firms that later hire them leniency prospective employers IMF four dimensions regulatory supervisory institutional budgetary independence and accountability hand in hand; Bank of England 2020 independence reform lowers non performing loans no efficiency cost; Federal Reserve budget control staggered terms for cause removal norms insulation earned and re earned competence strongest defense)',
        'independence is seat property not policy outcome irreducible outcome independent stake budget autonomy staggered tenure for cause removal narrow mandate policy disagreement not dismissal ground buys commitment from electoral incentives reputation is standing surviving outcome and can be spent or hostage to forecasts reversers revolving door capture reputation accountability demands crisis discretion fiscal dominance blame',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; institutional empirical claims not complexity',
        'an independent-regulator result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'unauthored pool bounded by authored frame, certificate self-issued; conditional A only under NC1/feasible anticheckers;'
new = 'unauthored pool bounded by authored frame, certificate self-issued; + oversight/whistleblowing/judicial-review/independent-regulator; seats outside in mandate but wired or captured inside; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 116: four institutional-seat rooms (WATSON derived) (2026-11-29)

Governing lines Fig 10 :85-93 re-opened: position selects occupant; outside the graded slice; no
gain from a particular reading; standing is a stake surviving outcome; a keeper with a reputation
to protect is disqualified. Four differing rooms instantiate institutional seats; all close negative.
 - Oversight offices: outside in mandate, wired inside; 2025 IG dismissals show notice protection
   bypassable; >99% acceptance is agreement, not correction.
 - Whistleblowing: inside-to-outside crossing; declare stake, test against ground not reporter;
   both bias against and for the messenger are live.
 - Judicial review: no force or will, only judgment; standard of review is the bond; reversers
   deference, capture, reputation, self-jurisdiction (Marbury fixes its own bounds).
 - Independent regulators: independence is seat property, not policy outcome; reputation is a
   standing stake that can be spent; revolving door captures the checker's future employer.
Derived: an institutional seat can be outside in mandate but is rewired inside by reporting lines,
budgets, capture, reputation or self-jurisdiction. Reversers named; none fired as receipts. Circle
unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 116 CLOSED with four WATSON-derived institutional-seat rooms (oversight / whistleblowing / judicial review / independent regulators):
  - OVERSIGHT: IG outside in mandate (noninterference, subpoena, public reports, peer counsel,
    Integrity Committee) but wired inside (reports to and supervised by head of audited establishment,
    budget through that head). 2025 dismissals: court ruled unlawful but refused reinstatement since
    re-removal after 30-day notice available. Ombudsman >99% acceptance is agreement, not correction.
  - WHISTLEBLOWING: inside-to-outside crossing. Good faith is reasonable belief not motive purity;
    retaliation scored by separate plausible link; channel is function of retaliation fear and firm
    size, not credibility; disgruntled motive falsified across 217 studies / 289458 participants.
    Both bias against and for the messenger live; provenance is legitimacy, not correctness.
  - JUDICIAL REVIEW: Federalist 78 no force or will but judgment; Federalist 51 ambition counteracts
    ambition; standard of review is the bond (Chevron deference bonded court inside agency slice,
    Loper Bright independent judgment cuts it). Reversers deference, capture (captured/rigged/skewed),
    reputation (court-curbing, strategic self-limitation), self-jurisdiction (Marbury fixes own bounds).
  - INDEPENDENT REGULATORS: independence is seat property not outcome (budget, staggered tenure,
    for-cause removal, narrow mandate); buys commitment (Barro-Gordon rules beat discretion, reputation
    partial); Rogoff appoints misaligned banker as bounded declared parameter; evidence lower inflation
    and lower NPLs without real cost; reversers revolving door capture, reputation spent or hostage,
    accountability demands, crisis discretion. Standing survives outcome only if declared non-removable.
Derived: an institutional seat can be outside in mandate but is rewired inside by reporting lines,
budgets, capture, reputation or self-jurisdiction — matching Fig 10 :93's disqualification of a
keeper with a reputation to protect. No source constructs an explicit NP-verifiable antichecker set A
over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none
fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
""", encoding='utf-8')
print('record appended')
