from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a proteomics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Steganography / covert channels originals (Cachin An Information-Theoretic Model for Steganography eprint 2000/028 Information and Computation 2004 perfect security D(P_C||P_S)=0 epsilon security D<=epsilon hypothesis-testing view of cover versus stego detection bounds; Simmons prisoners problem and subliminal channel CRYPTO 83 1984; Bahi Guyeux Heam A Complexity Approach for Steganalysis arXiv 1112.5245 secure hiding notion; Ke et al Steganography Security Principle and Practice arXiv 1806.03618 four security levels indistinguishability under open algorithms; deep learning data hiding survey arXiv 2107.09287 capacity imperceptibility robustness tradeoff; behavioral security covert timing arXiv 1910.09759; ECCC TR26-052 Hirahara Nanashima ell-gap ell^{1-o(1)} vs O(ell) Pessiland conditional unless NP subset coAM)',
        'verification here means steganalysis detection (binary cover-versus-stego classification) or a security proof of undetectability via relative-entropy indistinguishability; the ell-gap source is complexity theory outside this closure and explicitly conditional',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; undetectability is distributional, not witness checking',
        'a steganography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Side-channel attacks and hardware security originals (Blomer Guajardo Krummel provably secure masking of AES eprint 2004/101 formal masking security definition proof for one accessible intermediate result; Masure Cassiers Hendrickx Standaert eprint 2022/490 TCHES 2023 hypothetical information gives no general bound unless model assumptions match true leakage distribution training information metric and convergence rates; Meunier eprint 2026/2041 unified distinguisher framework CPA MIA templates TVLA t-test F-test KS Anderson-Darling MMD energy distance decomposed into four orthogonal components; Belaid Cassiers PERSEUS eprint 2025/1884 EUROCRYPT 2026 noisy leakage to random probing reduction masked AES-128 with 8 shares; Moos Saha Standaert eprint 2024/147 prime masking biases decrease exponentially in shares; Goodwill TVLA thresholds eprint 2016/513; Welch t-test limits eprint 2017/138; control arXiv cs/0304026 E k-Vertex-Cover NP-hard to approximate k-1-epsilon via multilayered PCP)',
        'verification means statistical leakage assessment or validation of countermeasures; the unified distinguisher theorem and masking proofs are genuine results inside the side-channel frame; TVLA detection can be disconnected from actual security level',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; leakage bounds are not complexity separations',
        'a side-channel result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cheminformatics / computer-aided drug discovery originals (chemical graphs descriptors fingerprints high-dimensional vectors Tanimoto similarity virtual screening QSAR QSPR; structure-based virtual screening docking enrichment ranking not exact solver; Beware of R2 independent test set gold standard training validation test splits cross-validation bootstrapping RMSE; applicability domain reliability envelope parameter and prediction uncertainty; deterministic clustering pairwise Tanimoto threshold similarity network; binary fingerprint bits substructure-screen keys accelerating subgraph isomorphism search; scaffold hopping learned representations; Ouroboros model molecular representation not a complexity bridge; ECCC TR26-052 ell-gap out of closure conditional unless NP subset coAM)',
        'verification/model validation means statistical validation via splits cross-validation external test sets R2 RMSE and applicability domains; fingerprint bits index substructures not SAT truth-table entries',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; molecular similarity is not Boolean assignment',
        'a cheminformatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Forensic accounting / fraud detection originals (Benford 1938 law of anomalous numbers 20000 first digits logarithmic distribution; Durtschi Hillison Pacini 2004 transaction-level digital analysis identifies accounts for further audit work nonconformance may be operating inefficiencies rather than fraud z-test chi-square; Beneish 1999 M-Score earnings manipulation detects approximately half prior to public discovery type I and type II cost tradeoffs; SOX 404 internal control assessment and auditor attestation reasonable assurance; SWGDE 18-F-002-2.0 2025 verification hash and chain of custody integrity; AICPA audit sampling 2025 confident decisions with less than 100 percent data tolerable misstatement sampling risk; Benford goodness-of-fit Pearson chi-square Kolmogorov-Smirnov z Watson U2 J2P)',
        'verification/detection here is audit evidence evaluation and statistical anomaly flagging under goodness-of-fit null tests plus hash-based integrity rechecking; a forensic flag is not a proof or witness check',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; audit sampling is evidence efficiency not advice-of-sampling',
        'a forensic-accounting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'rewriting undecidability outside P and NP; conditional A only under NC1/feasible anticheckers;'
new = 'rewriting undecidability outside P and NP; + stego/sidechannel/cheminformatics/forensic; stego undetectability distributional not NP; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 103: four differing security / measurement closures (2026-11-29)

 - Steganography: Cachin information-theoretic undetectability D(P_C||P_S)=0 for perfect security,
   epsilon-security D<=epsilon, hypothesis-testing detection bounds; Simmons prisoner problem;
   computational indistinguishability definitions. All inside the covert-channel frame. The
   ell-gap re-appears only as an out-of-closure ECCC TR26-052 receipt, conditional. No A.
 - Side channels: genuine internal structural results - provable masking security for one
   intermediate value; training-information bound and convergence rates; unified four-component
   distinguisher model; noisy-leakage to random-probing reduction; exponential bias decrease in
   prime-field shares. TVLA detection can be disconnected from actual security. No A.
 - Cheminformatics: fingerprints index substructures, not SAT truth-table rows; QSAR validation is
   splits/cross-validation/external test sets/applicability domain. No A.
 - Forensic accounting: Benford goodness-of-fit flags, audit sampling and hash chain-of-custody
   integrity checks; flags are not witnesses. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Fig 13 :28/:31-32 alternation source of recursion and randomness verified verbatim this run.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 103 CLOSED with four differing imports (steganography / side channels / cheminformatics / forensic accounting):
  - STEGANOGRAPHY: Cachin eprint 2000/028 / Information and Computation 2004 gives perfect security
    iff D(P_C||P_S)=0 and epsilon-security iff D<=epsilon, with hypothesis-testing detection bounds;
    Simmons CRYPTO 83 prisoners problem; computational indistinguishability definitions. Undetectability
    is distributional, not NP witness checking. ECCC TR26-052 re-found as the sole ell-gap receipt,
    outside this closure and conditional unless NP subset coAM. No A.
  - SIDE CHANNELS: genuine structural results inside the frame - provable masking security for one
    accessible intermediate value (eprint 2004/101); training-information bound and convergence
    rates (eprint 2022/490 TCHES 2023); unified four-component distinguisher model (eprint 2026/2041);
    noisy-leakage to random-probing reduction for masked AES-128 at 8 shares (eprint 2025/1884
    EUROCRYPT 2026); exponential bias decrease in prime-field shares (eprint 2024/147). TVLA detection
    can be disconnected from actual security (eprint 2017/138). No A.
  - CHEMINFORMATICS: substructure fingerprints, Tanimoto similarity, QSAR validation by external test
    sets and applicability domains. No A.
  - FORENSIC ACCOUNTING: Benford goodness-of-fit null tests, audit sampling, hash integrity and chain
    of custody; flag not witness. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Fig 13 :28 and :31-32 verified verbatim: alternation is the source of recursion and randomness.
Integrated into L2 import ledger and static SVG footer. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
