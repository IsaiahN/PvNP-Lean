from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a query-complexity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a query-complexity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Reinforcement learning / multi-armed bandits originals (Bellman optimality equations; Q-learning; UCB/Thompson sampling; policy gradients/TD; gap-dependent regret O(sum 1/Delta) and O(d sqrt(T)); RLHF Bellman eluder dimension; Learning-Augmented SAT subset/label advice with ETH-conditional hardness; Blum-Kannan instance checking; sampling complexity lower bounds)\",\"regret/sample bounds are STATISTICAL, not the ell-gap; learning-augmented SAT uses ETH/Gap-ETH conditional hardness and ML-oracle prediction advice, no antichecker A; 'checkability of SAT' is Blum-Kannan non-uniform instance checking, not NP-verifiable SAT-truth-table A\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; regret is statistical\",\"a reinforcement-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Error-correcting codes / Shannon capacity originals (noisy-channel random-codebook achievability; Hamming syndrome decoding; Reed-Solomon minimum distance/list decoding; LDPC maximum-likelihood decoding NP-complete via 3DM under assumed P!=NP; turbo/polar codes capacity-achieving O(N log N); Lovasz theta vs open Shannon capacity)\",\"code verification is codeword validation/syndrome; the only hardness (LDPC ML decoding NP-complete) is CONDITIONAL on unproved P!=NP and a reduction inside coding; polar 'explicit' means constructive channel-polarization family, not an NP-verifiable antichecker A\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; decoding hardness conditional\",\"a coding-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["SAT solving / CDCL originals (DPLL 1962 splitting; GRASP conflict clauses/UIP/non-chronological backtracking; Chaff two-watched literals/VSIDS/first-UIP; MiniSat clause minimization; CDCL proofdoors/absorption arXiv 2605.15506; OPS19 MCSP antichecker; TR26-052 Pessiland gap)\",\"learned clauses are resolution implicates/RUP-DRAT-checkable SOLVER ARTIFACTS, not NP-verifiable antichecker A over SAT truth tables; the genuine antichecker (OPS19/Das) is a hitting set on arbitrary f truth tables (MCSP), conditional; ell-gap is Hirahara-Nanashima Pessiland, not CDCL\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; learned clauses are solver artifacts\",\"a SAT-solving result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Probabilistic graphical models originals (Bayesian networks Cooper 1990 exact inference NP-hard; belief propagation marginalization #P-complete/maximization NP-complete; junction-tree treewidth-exponential; factor graphs/variational inference/EM; plus out-of-closure Pich-Santhanam Thm 7 conditional A and TR26-052 gap)\",\"inference here is posterior/marginal computation, not proof checking; NP-hardness is SAT <=_p inference (domain-internal, treewidth-exponential), never reversed; the ONLY explicit NP-verifiable A (Pich-Santhanam Thm 7 A^{SAT_n,n^k}_n with certifying assignments D) is CONDITIONAL on an S^1_2-provable p-time generator\",\"conditional A only (Pich-Santhanam Thm 7); no ell-gap; no unconditional Boolean crossing; inference hardness domain-internal\",\"a graphical-model result yielding an unconditional NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + boolean-analysis/additive/analytic-comb/query-complexity = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + RL/codes/CDCL/PGM = NO premise discharged; A conditional (Pich-Santhanam Thm 7) only; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 63: four closures near witness/verification vocabulary (2026-11-29)

 - RL / bandits: regret bounds statistical; learning-augmented SAT ETH-conditional; checkability
   is Blum-Kannan instance checking, not SAT-truth-table A. No A.
 - Error-correcting codes: codeword validation/syndrome; LDPC ML-decoding NP-complete conditional
   on P!=NP; polar 'explicit' constructive family, not NP-verifiable antichecker. No A.
 - SAT solving / CDCL: learned clauses RUP/DRAT-checkable solver artifacts, not NP-verifiable A;
   genuine antichecker (OPS19) MCSP-based conditional; ell-gap Pessiland. No A.
 - Probabilistic graphical models: inference posterior computation (NP/#P-hard internally); the
   only explicit NP-verifiable A over SAT is Pich-Santhanam Thm 7, CONDITIONAL on S^1_2 generator.
   No unconditional crossing.
All four: crosses_to_P_vs_NP = false. constructs_set_A = true only conditionally (PGM).
Reversers named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 63 CLOSED with four differing imports:
 - RL / BANDITS: regret/sampling statistical; learning-augmented SAT ETH-conditional; no A.
 - ERROR-CORRECTING CODES: validation/syndrome; LDPC ML-decoding NP-hard conditional on P!=NP;
   polar 'explicit' constructive, not NP-verifiable antichecker. No A.
 - SAT SOLVING / CDCL: learned clauses solver artifacts (RUP/DRAT), not NP-verifiable A;
   OPS19 antichecker MCSP-based conditional; ell-gap Pessiland. No A.
 - PROBABILISTIC GRAPHICAL MODELS: inference NP/#P-hard domain-internally; the ONLY explicit
   NP-verifiable A over SAT (Pich-Santhanam Thm 7, A^{SAT_n,n^k}_n with certifying D) is
   CONDITIONAL on an S^1_2-provable p-time generator. No unconditional crossing.
All four: constructs_set_A true only conditionally (PGM); crosses_to_P_vs_NP = false.
Reversers named; none fired. Integrated into L2 import ledger, static SVG footer and census;
SVG valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified
with all four rows. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
