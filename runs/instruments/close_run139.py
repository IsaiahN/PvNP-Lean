from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an anomaly-persistence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Idealized rationality originals (SEP philosophy economics perfect rationality perfect information infinitely divisible commodities clearly false exaggerations Friedman appraise narrow predictive success fundamental theory safe; Rizzo 2025 rationality axioms not normative modelling assumptions evaluation rational irrational cannot based structural criteria axioms too thin misleading no policy significance every violation redescribed away; Berg Gigerenzer 2010 as if behavioral economics neoclassical disguise psychological models add parameters fit outcomes rather than processes missing investigation whether deviators face economic losses repair state domain out of sample predictions; SEP decision theory redescription strategy absorbs any violation money pump dominated option inference real deviation self inflicted loss; SEP normative expected utility McGee 1991 maximizing EU not mathematically possible ideal computer limitless memory arithmetic undecidable representable not have Reality Condition; SEP descriptive vNM as if becomes really has postulate dubious von Neumann Morgenstern; arXiv 2207.02902 Nash equilibrium can calculated while does not exist no homomorphism values field; arXiv 2507.07052 Lean 4 FFSD satisficing formalization machine checked not antichecker)',
        'empty occupant impossible not rare undecidability licenses upgrading representable to really has normative certification deviations pathology immunity from disconfirmation redescription absorbs violations declaring stake makes false premise load bearing domain out of sample separates modelling from normative reversers as if defence idealization certifies real agent declared interest disqualifying',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; McGee undecidability computability not complexity Lean FFSD not reduction',
        'an idealized-rationality result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Ideal observer and impartiality originals (SEP impartiality 2026 Firth ideal observer entirely lacking particular interests incapable emotions idealization results individual removed concrete lives judgments irrelevant; Wikipedia Firth 1952 Brandt 1959 omniscience omnipercipience disinterested dispassionate consistency normalcy practitioners do not assert exist; Nagel view from nowhere objective perspective independently derived untenable; journalistic objectivity Rosen hide behind appearance objectivity unearned authority transparency corrective critics nearly impossible newspapers take point view stories covered; Geyh 2013 perfect impartiality complete absence bias at most ideal impartial enough realistic goal dimensions procedural political ethical; van Dongen Sikorski 2021 disclosure reveals financial ties does not safeguard actions introduce bias no scientific practice objective in sense; John BMJ 2019 COI disclosure no effect quality ratings reviewers believed correct bias; Makarem 2023 editors none reported COI recusal unused)',
        'stake free seat stipulated never occupied licence authority without seat universality without standpoint declaring buys named challengeable model outcome stake unavoidable reading interest disqualifying removed by recusal not announcement undeclared interest modelled unnamed model unchallenged reversers standard no real person meets undeclared interest as objectivity disclosure substitute removal',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; impartiality analogies filters',
        'an ideal-observer result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Zero risk and absolute safety originals (EPA 1990 Delaney paradox conflicting zero risk standard hindered reregistration negligible risk essentially no risk one in million; FDA 2026 additive shown cause cancer cannot used any level even minimal exposure lifetime risk less 0.0001 percent; GAO HRD 82 3 zero level unrealistic unreachable zero risk not realistic impossible goal better detection makes absolute recede; HSE R2P2 2001 duties qualified so far as reasonably practicable to avoid duties no one fulfil absolute safety cannot guaranteed commensurate risks; HSE 2026 SFAIRP tolerability framework tolerable not acceptable residual named review; probabilistic risk assessment 2026 Japanese 10 to minus 6 per year fatality goal PSA often no associated uncertainty; precautionary principle requiring proof no environmental harm implies accept no risk should not avoid all risks undeclared tradeoff; Vision Zero Tingvall 2022 design for human as we are not perfect human does not exist no alternative to zero although zero questionable provider cannot trade off life health)',
        'absolute licenses binary safe owned authority below detection read zero authored convention finding absence evidence absence authority defines quantity grades reconstruct claim cannot verify tradeoffs illegitimate suppress unauthored model declaring residual de minimis ALARP 10 to minus 6 checkable comparable locatable reversers redefine risk probabilistic goal as absolute idealized occupant',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; safety analogies filters',
        'a zero-risk result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Absolute security and privacy originals (Shannon 1949 perfect secrecy a posteriori equal a priori requires keys messages assume enemy knows system delineates opponent knowledge incompatibility desirable qualities; Dwork 2006 differential privacy Dalenius desideratum nothing learnable from database impossible formalization variant threatens nonparticipants new measure increased risk participation auditable parameter; NIST SP 800 207 2020 zero trust abstract definition no implicit trust location discrete per session authentication authorization; one time pad conditions key at least plaintext truly random never reused completely secret solves few practical problems QKD implemented correctly attacks real systems universal hashing for any p greater zero forgery bound; information theoretic security capacities not computable unless Alice knows Eve channel assumption non useful; DP 2026 fundamental law information recovery noise required depends privacy loss parameter false sense security incompatible justified representation Pareto efficiency Condorcet implementation gap floating point timing; Netflix deanonymization little auxiliary metadata defeats anonymization; Sanchez 2015 reidentification overestimated poor undocumented methods verdict flips specification)',
        'absolute quantifies occupants do not exist certifies nothing or substitutes imaginary occupant unlimited key true random zero metadata omniscient defender declared threat model buys named occupant checkable budget Shannon enemy knows system DP epsilon delta adjacency composition NIST discrete per session reversers guarantee narrowed no real deployment threat model trivially satisfied ideal cited as real implementation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional crypto strings filters',
        'an absolute-security result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'refuse the enumerable bound term with a persistent non-trending residual, not the instrument or the last report; conditional A only under NC1/feasible anticheckers'
new = 'refuse the enumerable bound term with a persistent non-trending residual, not the instrument or the last report; + idealized-rationality/ideal-observer/zero-risk/absolute-security: a rule no real occupant can meet is an idealisation, declare the stake and the residual instead; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 139: the prohibition no real occupant can satisfy (WATSON derived) (2026-11-29)
Fig 10 :53-66 mined: a rule no real occupant can meet is an idealisation; an undeclared interest is
modelled anyway and an unnamed model runs unchallenged. Four differing rooms all close negative.
 - Idealized rationality: EU maximization impossible even for an ideal computer (McGee); the impossible
   occupant licenses the Reality Condition and immunity from disconfirmation.
 - Ideal observer: the stake-free seat is stipulated, never occupied; disclosure is not removal (BMJ RCT);
   "impartial enough" per seat is the real standard.
 - Zero risk: GAO "zero risk is not realistic"; HSE SFAIRP avoids duties no one can fulfil; declaring the
   residual is a position a real occupant can meet and a verifier can fail.
 - Absolute security: perfect secrecy requires a declared threat model and a resource price; DP replaces
   an impossible promise with an auditable parameter.
Derived: declare the stake and the residual; an absolute nobody can meet moves the model into the unnamed.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 139 CLOSED with four WATSON-derived idealisation rooms (idealized rationality / ideal observer / zero risk / absolute security):
  - IDEALIZED RATIONALITY: McGee (1991) — maximising expected utility is impossible even for an ideal computer
    with limitless memory because arithmetic is undecidable. The empty occupant licenses upgrading representability
    to possession (Reality Condition), normative certification of deviations as pathology, and immunity from
    disconfirmation ("fundamental theory is safe"). Rizzo: the axioms are modelling assumptions, not normative.
    Reversers as-if defence, idealisation certifying a real agent, declared interest treated as disqualifying.
  - IDEAL OBSERVER: Firth's ideal observer is disinterested and dispassionate and "does not actually exist";
    the licence is authority without a seat. Geyh's "impartial enough" per seat is the real standard. van Dongen:
    disclosure reveals ties but does not safeguard the experiment; the BMJ RCT found COI disclosure changed no
    ratings; absent declarations are read as absence of interest while recusal goes unused.
  - ZERO RISK: GAO "zero risk is not realistic; it is an impossible goal"; HSE qualifies duties with SFAIRP
    "to avoid the imposition of duties that no one can fulfil." EPA/FDA keep the Delaney absolute in words while
    redefining the graded quantity as negligible risk (1 in a million); a 10^-6/yr goal is cited as if absolute;
    Vision Zero installs the perfect human. Declaring the residual gives a position a real occupant can meet
    and a verifier can fail.
  - ABSOLUTE SECURITY: Shannon's perfect secrecy requires keys >= messages and a declared threat model ("enemy
    knows the system"); Dalenius' goal is impossible and DP replaces it with an auditable risk parameter; NIST
    zero trust is an abstract definition requiring discrete per-session authentication. Reversers guarantee narrowed
    until no real deployment qualifies, threat model trivially satisfied, ideal cited as real implementation.
Derived: declare the stake and the residual; an absolute no real occupant can meet moves the model into the unnamed.
No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or
crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
