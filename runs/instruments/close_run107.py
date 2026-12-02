from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a PUF result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Certificate transparency and append-only logs originals (RFC 6962 and RFC 9162 Merkle trees signed tree heads SCT inclusion proofs consistency proofs monitors and auditors verify without authoring leaves; RFC 9162 section 11.3 concedes split-view circumvention and the log must be treated as trusted third party; draft-ietf-trans-gossip-05 names partitioning attack each client verifies append-only locally yet sees unique view expired IESG dead; Sigstore Rekor immutable tamper resistant ledger for software supply chain metadata; google trillian verifiable data store separates submitter committer verifier; transparency.dev names verifier seat as design requirement)',
        'two non-author seats user agents hold preloaded trust anchors and monitors hold signed tree heads they did not author; verifier checks inclusion and consistency without issuing leaves; reverser is the log presenting split views locally valid proofs certify a globally false single-history claim; monitor turned relay becomes a party to the claim downstream not origin; anchor-author gap converted into probabilistic detection problem',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; protocol specifications and ecosystem descriptions only',
        'a certificate-transparency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Timestamping and notarial proof of existence originals (RFC 3161 TSP genTime issuer-signed audit trail and two TSAs as only remedies for false backdated tokens; Haber Stornetta 1991 linked witness time stamping infeasible to backdate even with user and service collusion not all witnesses no service record keeping; Bitcoin proof of work chain timestamp backdating has cost redo PoW and overtake honest chain SPV checks headers and Merkle branch but cannot check transaction validity; RFC 4998 evidence record syntax archive timestamp chains renew earlier token but forged first token laundered not cured retrospective algorithm weakening loses probative force; proof of existence client submits digest only; git sealing plus Bitcoin manifest timestamps and frozen evaluator as practice receipt)',
        'no single issuer is structurally unable to backdate genTime is an assertion; verifier checks hash and link structure without authoring but never re-derives when datum first existed it imports asserted time; pin is threshold and cost claim never absolute; breaks at one compromised issuer witness collusion renewal laundering retrospective algorithm weakening single published head',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; time anchor stays cost claim not unauthorable time',
        'a timestamping result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Pre-registration and replication institutions originals (Ioannidis 2005 why most published research findings are false flexibility low power bias and number of teams; Nosek 2018 preregistration revolution analysis plan committed without advance knowledge of outcomes registry as third party timestamp bright line prediction versus postdiction in principle forking paths and hindsight break it; registered reports stage 1 in principle acceptance protocol deposit before data stage 2 adherence check 96 percent significant in standard psychology versus 44 percent of hypotheses in registered reports; adherence about 60 percent disclosed outside reviewed formats reviewers often do not check; Kahneman adversarial collaboration signed public preregistration mediator neutral labs 15 IQ points post hoc renege in good faith; Nature 2025 six labs 256 participants reviewers reports published; replication crisis 36 percent psychology 50 percent Many Labs 2 11 percent Amgen)',
        'record fixed before result by institutional timestamp not by logic; researcher institutionally unable to author anchor after seeing outcome; reviewer check is comparison not re-authorship; reversers forking paths undisclosed deviations optional stopping selective reporting file drawer low power post hoc rationalization and verifiers who do not check; audit institution for error rates not proof',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; institutional and evidential only',
        'a preregistration result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Certified reference materials and standards bodies originals (NIST SRM certified property value metrologically traceable to SI suitable for unbiased calibration fitness scoped to intended use; NIST traceability policy unbroken chain of calibrations each adding uncertainty provider responsible for support user responsible for assessing traceability alone does not guarantee fitness for purpose; NIST kilogram introduction measured mass of each standard drifted over time 2018 vote replaced IPK with Planck constant; SI brochure appendix 2 practical realisations consensus revised document; JCGM GUM VIM JCGM 106 uncertainty in conformity assessment budget not bare anchor decides conformity; CIPM MRA peer reviewed approved CMCs inter lab equivalence convention governed; comparison reports matrix bound high protein food matrix abiotic sediment traceability breaks at matrix mismatch; SRM FAQs period of validity expiration when instability might affect fitness)',
        'external anchor authored by certifying body not by measuring lab but anchor is not self applying user authors the chain link to it; pin breaks at matrix mismatch drift uncertainty budget scaling and consensus conventions that revise the anchor identity and acceptance decision; note no governing Tether figure SVG present in this workspace for external anchor shape recorded as gap not permission',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certified value not NP-verified chain not polynomial check consensus not mathematical truth',
        'a reference-materials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'pin survives contact only when law, not description or variation; conditional A only under NC1/feasible anticheckers;'
new = 'pin survives contact only when law, not description or variation; + CT/timestamping/preregistration/reference-materials; un-authored seat is institutional and breakable; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 107: four un-authored-seat rooms (WATSON derived) (2026-11-29)

WATSON re-census from run 106 residual: law-level pins are frame-relative, so the next shape is
a seat that holds an anchor it did not author and transmits verdicts without issuing them
(Fig 10 :239-241, :245, :257; Fig 2 :711). Four differing rooms instantiate it; all close negative.
 - Certificate transparency: monitor holds signed tree head it did not author; reverser is the log
   split view (partitioning attack); RFC 9162 concedes log is trusted third party; gossip draft dead.
 - Timestamping: no issuer is structurally unable to backdate; genTime is an assertion; pin is
   threshold and cost claim; verifier imports asserted time, never re-derives first existence.
 - Pre-registration: record fixed before result by institutional timestamp, not logic; reversers
   forking paths, undisclosed deviations, non-checking reviewers; audit institution not proof.
 - Reference materials: external anchor authored by certifier, but user authors the chain link;
   pin breaks at matrix mismatch, drift, uncertainty budget, consensus revision.
Derived: an un-authored seat is institutional, breakable at the human or convention layer; no
absolute anchor appears outside the law-level case of run 106. All constructs_set_A false,
crosses_to_P_vs_NP false. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 107 CLOSED with four WATSON-derived un-authored-seat rooms (CT / timestamping / preregistration / reference materials):
  - CT: user agents and monitors hold anchors they did not author and verify inclusion and consistency
    without issuing leaves; RFC 9162 section 11.3 concedes split-view circumvention and that the log
    must be treated as trusted third party; gossip draft is IESG dead. Reverser: partitioning attack,
    locally valid proofs certify a globally false single-history claim. Anchor-author gap becomes
    probabilistic detection, not removal.
  - TIMESTAMPING: no single issuer structurally unable to backdate; genTime issuer-signed; RFC 3161
    remedies are audit trail plus second TSA; Haber-Stornetta infeasible against user plus service
    collusion, not all witnesses; Bitcoin backdating has cost (redo PoW, overtake honest chain);
    verifier checks hash and link structure but imports asserted time. Pin is threshold/cost claim.
  - PREREGISTRATION: fixed record before result by institutional timestamp not logic; registered reports
    stage 1 in principle acceptance and protocol deposit, stage 2 adherence; reversers forking paths,
    undisclosed deviations, optional stopping, file drawer, low power, post hoc rationalization,
    verifiers who do not check; audit institution for error rates, not proof.
  - REFERENCE MATERIALS: external anchor certified by body not lab, but user authors chain link;
    NIST traceability alone does not guarantee fitness for purpose; pin breaks at matrix mismatch,
    drift (IPK replaced by Planck constant), uncertainty budget scaling, consensus conventions.
    Agent noted no governing Tether figure SVG for external-anchor shape in this workspace; recorded
    as a gap, not permission for the analogue to decide.
Derived: un-authored seats are institutional and breakable at the human or convention layer; no
absolute anchor appears outside the law-level case. No source constructs an explicit NP-verifiable
A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. All reversers named;
none fired as receipts. Fig 8 :54 and Fig 9 :60 applied. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
