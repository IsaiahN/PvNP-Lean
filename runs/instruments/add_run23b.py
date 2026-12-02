from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a speech/audio result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a speech/audio result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Deep learning architecture originals (Vaswani Transformer 2017; Goodfellow GANs minimax game; He ResNet; Rumelhart-Hinton-Williams backprop 1986; Simonyan-Zisserman VGG; Hochreiter-Schmidhuber LSTM; LeCun LeNet)\",\"weight-learning architectures: attention, generator/discriminator minimax, skip connections, gradient backprop; GAN 'adversarial' is a two-network game, not an NP verifier; network depth is layers, not advice length ell\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; all optimization/architecture\",\"a deep-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. speech/audio) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. speech/audio/deep-learning) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 23, part 1: deep learning architecture originals (2026-11-29)

Opened Vaswani Transformer, Goodfellow GANs, He ResNet, Rumelhart-Hinton-Williams
backpropagation (1986), Simonyan-Zisserman VGG, Hochreiter-Schmidhuber LSTM and
LeCun LeNet. These are weight-learning architectures: attention, generator/
discriminator minimax games, skip connections and gradient backprop. GAN
'adversarial' is a two-network game, not an NP verifier; network depth is layers,
not advice length ell. No explicit NP-verifiable A, no advice gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a deep-learning
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
