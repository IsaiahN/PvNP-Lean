from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a BDD result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Probabilistically checkable proofs originals (PCP theorem PCP[O(log n),O(1)] = NP Arora Lund Motwani Sudan Szegedy 1998 ECCC TR98-008 logarithmic randomness constant queries completeness 1 soundness 1/2; Dinur gap amplification ECCC TR05-046 SAT in PCP_{0.5,1}[log(n polylog n),O(1)]; Arora survey local checkability global properties by few random spot-checks; BGHSV robust PCP of proximity length exp(log^e n) times n constant queries proof composition; Paradise smooth strong canonical PCPP bijection NP witnesses to correct proofs presupposes witnesses; conditional implication NP contained in PCP(o(log n),o(log n)) implies P=NP)',
        'the verifier holds the proof as an oracle reads O(1) bits from an exponentially long string authors only query addresses and cannot reconstruct the proof it checks; pinned ground is the fixed instance x; the P implication is conditional only and runs forward from P not equal NP',
        'no NP-verifiable A over SAT truth tables constructed here; no ell-gap; no Boolean crossing; unreconstructing is a query-bounded property inside the PCP frame',
        'a PCP result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Multi-prover interactive proofs originals (Babai Fortnow Lund MIP=NEXP two provers suffice constant round; Ito Vidick MIP* contains NEXP multilinearity test entangled correlations approximated by shared randomness; Ji Natarajan Vidick Wright Yuen MIP*=RE refutes Tsirelson Connes; Gutoski competing no-signalling teams two-turn subset of PSPACE; Asadi Hasegawa Le Gall leakage robust two-prover one-round MIP and MIP* for NEXP and RE non-communication load-bearing freely communicating collapses to single prover; Kempe Kobayashi Matsumoto Vidick public-coin classical MIP equivalent to single prover entanglement restores one-round quantum; Ito et al NEXP 3-prover 1-round binary perfect completeness soundness 1-2^{-poly})',
        'non-communication and verifier-private randomness are the load-bearing conditions; sharing a strategy or public coins collapses multi-prover power to single prover which is Fig 2 shared evidence pool realized as a theorem; entanglement correlates at origin but is not signalling; the check is unauthorable inside the interactive-proof frame only',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MIP=NEXP and MIP*=RE are frame-local equalities',
        'an MIP result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Random oracle model and Fiat-Shamir originals (Bellare Rogaway 1993 ROM all claims of provable security are claims within ROM instantiating with h is a heuristic h cannot be like a random function because it has a short description; Canetti Halevi Rothblum 1998 schemes secure in ROM but any implementation insecure no correlation intractable function ensembles; Goldwasser Kalai Rothblum 2003 FS yields insecure signatures for any hash under OWFs verifier next message public predictable; correlation intractability is the soundness hinge; Random Oracle Hypothesis refuted by IP=PSPACE versus IP^A strictly subset PSPACE^A for random A a.s.; Lipton Young every language has anticheckers small hard multisets NP-verifiable by guessing; CCC 2026 efficient adversaries poly-size A and F with EF proofs conditional Condition 2 implies NP not in Circuit[n^ell]; ECCC TR23-199 witnesses w_n^k(f) with SF-constructible anticheckers conditional)',
        'agent flagged constructs_set_A true and crosses_to_P_vs_NP true but BOTH flags are conditional not ground-certified; Lipton Young existence is by von Neumann min-max nonconstructive; CCC 2026 efficient EF proofs are assumed not proved; TR23-199 needs feasible S1_2-provable anticheckers and EF not p-bounded; filter not verdict per Fig 9 :60',
        'conditional implication recorded as filter not as crossing; no unconditional receipt; pin reversal hard on A to easy everywhere is conditional on constructive anticheckers',
        'a random-oracle result yielding an unconditional ground-certified antichecker or Boolean crossing',
    ],
    [
        'Deniable proofs and witness hiding originals (Feige Shamir STOC 90 witness hiding and witness indistinguishability WI preserved under arbitrary composition parallel execution WH for statements with two independent witnesses; no simulator for WI WH defined by witness extractor; WH hides whole witnesses only partial leakage permitted communication tape may serve as evidence protocol took place; Kuykendall Zhandry TCC 2020 non-interactive WH via NIWI unique-witness WH needs weak witness encryption nonexistence in NP intersect coNP round complexity open; proof of knowledge validity by external extractor with rewind not verifier ignorance; Jakobsson Sako Impagliazky EUROCRYPT 96 designated verifier proofs only specified verifier convinced even sharing all secrets trapdoor commitments; Schoenmakers designated verifier nontransferability added property; deniable authentication OTR MAC keys revealed after use; Wang 2008/159 Sim under DDH nontransferability by reconstructability in verifier hands)',
        'non-reconstruction supported by witness hiding but only of whole witnesses and without transcript nontransfer; nontransfer supported by designated verifier and deniable proofs by reversing Fig 10 reconstruction is deliberately lodged in verifier as a right to deny; all results are simulator or extractor indistinguishability under assumptions one-way functions DDH trapdoor commitments',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; computational assumptions not receipts',
        'a deniability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'BDD log factor is time not size, ordering NP-hard; conditional A only under NC1/feasible anticheckers;'
new = 'BDD log factor is time not size, ordering NP-hard; + PCP/MIP/ROM/deniability; MIP non-communication load-bearing; ROM antichecker flags conditional not receipt; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 105: four WATSON-shape imports (unauthorable checker, pinned ground) (2026-11-29)

WATSON derived the shape from Fig 2 :29-33, Fig 10 :42-43, Fig 9 :19. Four differing rooms
instantiate it. All four close without a ground-certified crossing. The ROM agent flagged
constructs_set_A and crosses_to_P_vs_NP true, but both rest on unproved premises (von Neumann
min-max existence, assumed EF proofs, S1_2-provable anticheckers) and are recorded as FILTERS
not VERDICTS per Fig 9 :60.
 - PCP: query-bounded verifier cannot reconstruct the proof; NP=PCP[log n,1]; P implication conditional.
 - MIP: non-communication and private randomness load-bearing; public coins or strategy sharing
   collapse to single prover; MIP=NEXP, MIP*=RE, no-signalling PSPACE; frame-local.
 - ROM: oracle unauthorable until instantiated; CHK and GK03 separations; Lipton Young antichecker
   existence nonconstructive; CCC 2026 efficient EF proofs assumed; TR23-199 conditional.
 - Deniability: witness hiding non-reconstruction of whole witnesses only; nontransfer by lodging
   reconstruction in the verifier as a right to deny; all under assumptions.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 105 CLOSED with four WATSON-shaped imports (PCP / MIP / ROM / deniability):
  - PCP: verifier holds proof as oracle, reads O(1) bits from exponentially long string, authors
    only query addresses; Fig 10 :42-43 realized. NP=PCP[log n,1]; NP in PCP(o(log n),o(log n))
    implies P=NP conditionally. No A, no crossing.
  - MIP: non-communication and verifier-private randomness are load-bearing; public-coin classical
    MIP collapses to one prover (Kempe et al.), communicating provers collapse to single prover
    (Asadi et al.) -- Fig 2 shared-evidence-pool panel as a theorem. MIP=NEXP, MIP*=RE, no-signalling
    PSPACE. Frame-local; no A, no crossing.
  - ROM: oracle is pinned ground no finite party can author; on instantiation the adversary feeds
    the implementation's own code back (CHK) or predicts the public next-message function (GK03).
    FLAGGED TRUE BY AGENT BUT DOWNGRADED: Lipton Young anticheckers exist by von Neumann min-max,
    nonconstructive; CCC 2026 EF proofs assumed not proved; ECCC TR23-199 needs feasible S1_2
    anticheckers plus EF not p-bounded. Conditional implication = filter, not verdict (Fig 9 :60).
  - DENIABILITY: witness hiding denies whole witnesses only and permits partial leakage; designated
    verifier and deniable proofs achieve nontransfer by lodging reconstruction in verifier as a
    right to deny; all under OWF/DDH/trapdoor assumptions. No A, no crossing.
All four: no ground-certified crossing. Reversers named; none fired as receipts. Fig 8 :54 and
Fig 9 :60 applied to the conditional flags. Circle unchanged: one composition, eight rules, four
open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
