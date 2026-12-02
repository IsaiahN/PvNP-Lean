from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an OS/concurrency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an OS/concurrency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Speech / audio signal processing originals (mel-frequency cepstrum; HMM ASR Viterbi/forward-backward; Dudley vocoder 1937; linear predictive coding Itakura-Saito/Atal-Schroeder; Bogert-Healy-Tukey cepstrum; STFT Gabor limit; audio compression)\",\"spectral features, source-filter coding and polynomial Viterbi/forward-backward dynamic programs; the only gap is the time-frequency uncertainty principle, not an ell-advice gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Gabor uncertainty is signal processing\",\"a speech/audio result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. PL-semantics/networks/NLP/OS-concurrency) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. speech/audio) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 23, part 3: speech / audio signal processing (2026-11-29)

Opened mel-frequency cepstrum, HMM speech recognition (Viterbi, forward-backward),
Dudley's vocoder (1937), linear predictive coding, Bogert-Healy-Tukey cepstrum,
short-time Fourier transform and audio compression. These are spectral features,
source-filter coding and polynomial dynamic programs; the only gap is the
time-frequency uncertainty principle (Gabor limit), not the ell-advice gap. No
explicit NP-verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a speech/audio
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
