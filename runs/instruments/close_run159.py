from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an unsealed-time-axis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Sufficient statistic originals (Halmos Savage 1949 Radon Nikodym factorization T sufficient densities products first depends outcome through T only second independent unknown measure conditional law given T same every measure; METRON 2013 conditional distribution X given T t free theta iff Fisher information T equals X sufficiency indexed named theta same conditional law gathering more data render non sufficient; Montanari 1409.3821 data reduction sufficient statistics computation explosion sampling p theta dot T impossible unless RP equals NP conditional assumption analogous P not NP; information bottleneck 2004.14941 T X trivially sufficient identity map no reduction Markov Y T X I X Y I X T; minimal sufficient 2603.10288 pointwise proportionality false densities a e versions theta dependent null sets version robust countable theta subset; decentralized sufficiency 1207.3265 inference depend X only through T X local sufficiency global under conditional independence NP complete inherited hardness; Basu complete sufficient independent every ancillary uniform theta theta 1 counterexample).',
        'factorization f x theta g T x theta h x seam only g theta h occasion residue statistic method reapplicable parameter bearing free particular x sample source receiver reconstruct claim cannot verify reversers wrong parameter summary fitted own sample version dependence T X trivially sufficient description one occasion',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; RP not NP standard assumption conditional filter',
        'a sufficient-statistic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Federated learning originals (FedAvg 1602.05629 client local dataset never uploaded only update communicated updates never contain more information raw data data processing inequality privacy depends content updates; deep leakage gradients 1906.08935 dummy inputs labels optimized gradient match fully reveal private training data inputs labels; inverting gradients 2003.14053 any input fully connected layer reconstructed analytically remaining architecture irrelevant 100 local steps 100 image averaging some images recoverable; secure aggregation 1611.04482 elements range 0 R integer clipping scaling quantization non zero gradients reveal words typed incompatible most CNN; DP FedAvg 1710.06963 clipping bound S noise sigma sampling q treated hyperparameter tuned empirically provable DP only guarantee inversion; survey 1912.04977 training data decentralized minimization what crosses seam privacy open updates leak).',
        'update exists relative shared model head start characterised dimension range clipping noise weighting epochs minibatch method product not specimen source stays inversion receiver knows F W seam collapses DLG Geiping analytic reconstruction protection tuned protected range local update replay occasion non IID reversers gradient inverted source guard calibrated own input replay one occasion',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; optimisation and crypto filters',
        'a federated-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Residual diagnostics originals (Anscombe 1973 graphs statistical analysis numerical calculations exact graphs rough four datasets identical summaries graph differently transformed view makes failure visible; Cook 1977 influence confidence ellipsoids studentized residuals variances predicted values per point characterised dependence report; Cook Weisberg 1999 useful graphs context theory bare picture source records description one occasion; lack of fit sum of squares remainder attributed lack fit pure error decomposition what model missed versus irreducible; Gelman Meng Stern 1996 realized discrepancy aspect indexed reference distribution auxiliary statistics held fixed replication not antichecker; Box 1976 iteration theory practice error signal difference prediction known true feedback loop learning; population predictive checks 1908.00882 uses data twice posterior predictive and reference memorising model passes held out remedy; posterior predictive null 2112.03333 data one model pass predictive check designed another passing not grounding).',
        'residual per slot transform gap prediction observation characterise aspect reference ground provenance compression reapply another frame dataset source carries source frame one occasion hand rows over checker acquires frame grades own picture agreement correlation not triangulation reversers check fitted data diagnoses source leak one occasion promoted method',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; auxiliary statistics not antichecker filters',
        'a residual-diagnostics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Differential privacy originals (Dwork McSherry Nissim Smith 2006 TCC calibrate noise sensitivity true answer perturbed Laplace Delta f epsilon composition budget only noised aggregate crosses source stays trusted server; Fioretto 2411.04710 DP definition requirement not algorithm output distributions adjacent datasets unbounded adversary; reconstruction theory Dinur Nissim giving overly accurate answers too many questions destroy privacy all but 4 alpha n secret bits membership reconstruction over public universe preventing reconstruction not preserving privacy; enhanced MIA 2111.09679 one bit secret presence absence fixed worst case record dataset game resembles DP definition; NIST synthetic data 1911.12704 statement about mechanism not data post processing g M X also epsilon DP methods cross up sanitised marginals not source rows; Guepin 2307.01701 synthetic data alone 62.8 percent MIA accuracy trace target survives replay source; Ganev 2312.05114 similarity metrics non contrastive differencing attacks 100 percent CE1 exact replica passes all tests privacy property data not generating process).',
        'release characterised noise law sensitivity epsilon adjacency composition post processing immunity mechanism not data source rows stay round trip release inference gap bounded e epsilon reversers round trip run backwards membership reconstruction solves bit epsilon hides epsilon tuned data protects leak in out synthetic replay source recording not residual',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; DP mechanisms filters',
        'a differential-privacy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'sealed equivalence closes a level and becomes the atom for the next, rungs between seals are one stratum, time axis stays unsealed and suspected seals are filters; conditional A only under NC1/feasible anticheckers'
new = 'sealed equivalence closes a level and becomes the atom for the next, rungs between seals are one stratum, time axis stays unsealed and suspected seals are filters; + sufficient-statistic/federated-learning/residual-diagnostics/differential-privacy: bring a characterised residual never the source, only methods cross up and head starts down, inversion of the residual to its source is the reverser; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 159: bring a characterised residual, never the source (30 Nov 2026)
Fig 10 :50-51 mined: the seat carries a described gap, not the source that produced it; Fig 4 :22-26 only
methods cross up, only head starts come down. Four differing rooms all close negative.
 - Sufficient statistics: factorization f(x|theta)=g(T(x)|theta)h(x) is the seam; the statistic crosses, the
   sample stays; reversers wrong parameter, summary fitted to its own sample, T=X trivially sufficient.
 - Federated learning: the client update is a residual relative to the shared model; the source dataset stays;
   reversers gradient inversion (DLG, Geiping), guard tuned on protected data, local update replaying one occasion.
 - Residual diagnostics: a residual is already a per-slot transform; characterising it declares aspect, reference
   and provenance; reversers check fitted to its data, leak of source records, one occasion promoted to a method.
 - Differential privacy: the guarantee is a property of the mechanism, not the data; reversers membership
   inference and reconstruction (the round trip run backwards), epsilon tuned on protected data, synthetic replay.
Derived: only a characterised residual may cross; inversion back to its source dissolves the seam and the ground.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 159 CLOSED with four WATSON-derived handoff rooms (sufficient statistics / federated learning / residual diagnostics / differential privacy):
  - SUFFICIENT STATISTICS: the factorization f(x|theta)=g(T(x)|theta)h(x) is the seam itself — only g carries theta,
    so the statistic (a method, parameter-bearing, free of the particular x) crosses and the sample (the source,
    the occasion) stays; a receiver holding x could reconstruct the claim it grades. Reversers sufficiency for the
    wrong theta, a summary fitted to its own sample (Radon-Nikodym version dependence breaks pointwise
    proportionality), and treating T=X as a report — trivially sufficient but "a description of one occasion."
    Montanari works conditionally on RP!=NP and proves neither cross-Boolean result.
  - FEDERATED LEARNING: FedAvg keeps D_u on device and sends only the update relative to the shared head start
    theta^t; the update is a method-product characterised by dimension, range, clipping, noise, weighting, epochs.
    Reversers gradient inversion (DLG dummy-gradient matching; Geiping analytic reconstruction of any fully
    connected layer's input, 100-step/100-image averaging still leaks), secure aggregation tuned on the protected
    residual's own range, and a small non-IID local update that is a recording replayed upward.
  - RESIDUAL DIAGNOSTICS: a residual is already a per-slot transform (gap between prediction and observation);
    characterising it means declaring aspect, reference distribution, ground, provenance and what compression
    gave up (Anscombe, lack-of-fit/pure error, Cook distance, realised discrepancy). Hand over the dataset instead
    and the checker acquires the frame it was meant to grade, so agreement becomes correlation. Reversers a check
    fitted to the data it grades (population predictive double use), a plot leaking source records, and one
    occasion's residual promoted to a reusable method.
  - DIFFERENTIAL PRIVACY: a DP release is a property of the mechanism, not the data (Dwork, Fioretto, NIST);
    the post-processing theorem is "only methods cross up." Membership inference and reconstruction are the round
    trip run backwards — they solve for the in/out bit epsilon was designed to hide. Reversers epsilon or a
    similarity metric tuned on the protected data (Ganev non-contrastive tests, differencing at 100 percent),
    a release leaking membership, and a synthetic dataset that is a replay of the source (Guepin 62.8 percent MIA).
Derived: only a characterised residual may cross a seam; inverting it back to its source dissolves both the seam
and the ground. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes
the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one
composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
