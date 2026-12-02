from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a data-mining result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a data-mining result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computational chemistry / materials originals (Hartree-Fock SCF; Kohn-Sham DFT 1965; molecular dynamics; Metropolis Monte Carlo 1953; finite element method; Car-Parrinello 1985)\",\"variational mean-field SCF, density-functional iteration, Newtonian integration and Monte Carlo sampling; known NP/Ising instances embed INTO Hartree-Fock making it NP-hard, and DFT is QMA-classified; hardness runs one way into the physical method\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP-hardness compatible with both P=NP and P!=NP\",\"a chemistry/materials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. speech/audio/deep-learning/data-mining) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. speech/deep-learning/data-mining/chemistry) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 23, part 2: computational chemistry / materials (2026-11-29)

Opened Hartree-Fock SCF, Kohn-Sham DFT (1965), molecular dynamics, Metropolis
Monte Carlo (1953), finite element methods and Car-Parrinello (1985). These are
variational mean-field iteration, density-functional self-consistency, Newtonian
integration and Monte Carlo sampling. The only complexity receipt runs one way:
known NP/Ising instances embed INTO Hartree-Fock making it NP-hard, and DFT is
QMA-classified. That hardness is compatible with both P=NP and P!=NP. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a chemistry result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 23 CLOSED with four differing imports:
 - DEEP LEARNING: Transformer, GANs minimax, ResNet, backprop, VGG, LSTM, LeNet;
   GAN 'adversarial' is a two-network game, not an NP verifier; depth is layers,
   not advice length. No A, no crossing.
 - COMPUTATIONAL CHEMISTRY: Hartree-Fock SCF, Kohn-Sham DFT, MD, Monte Carlo,
   FEM, Car-Parrinello; NP/Ising instances embed INTO Hartree-Fock (NP-hard) and
   DFT is QMA, one-way and compatible with both P=NP and P!=NP. No A, no crossing.
 - SPEECH / AUDIO: mel-cepstrum, HMM Viterbi/forward-backward, vocoder, LPC,
   cepstrum, STFT; the only gap is the Gabor time-frequency limit. No A, no crossing.
 - DATA MINING: Apriori downward closure (anti-monotonicity) is the domain's
   literal closure, not a complexity boundary; k-means NP-hardness conditional;
   ID3/TDIDT greedy heuristics. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
