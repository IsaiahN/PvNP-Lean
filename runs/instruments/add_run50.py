from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a surveying result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a surveying result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Crystallography / structure determination originals (Bragg law n*lambda=2d*sin(theta); phase problem as inverse problem; Hauptman direct methods 1985 Nobel; Laue diffraction Fourier intensity; phase retrieval Gerchberg-Saxton/HIO/SDP ill-posed; protein crystallography structure solution)\",\"structure solution is a DOMAIN-INTERNAL inverse problem: recover electron density/Fourier phases from measured intensities under physical constraints (positivity, atomicity, anomalous signal, iterative projection); 'constraint' means physical density, not a verifier over SAT assignments; targeted arXiv query for crystallographic phase problem NP-hard returned nothing\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; inverse-problem difficulty is ill-posedness/non-uniqueness\",\"a crystallography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Sleep / circadian science originals (24-hour circadian oscillation and zeitgeber entrainment; suprachiasmatic nucleus pacemaker; REM sleep Kleitman/Aserinsky 1953; melatonin; Aschoff rules/bunker experiments; Borbely two-process Process C/Process S model)\",\"empirical sleep/circadian biology: 24-hour oscillators, SCN pacemaking, REM physiology, melatonin signaling and homeostatic/circadian variables; 'formalization' in chronobiology means entrainment models, not formal languages or NP verification\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; biological oscillator models\",\"a sleep/circadian result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Bioethics / medical ethics originals (Hippocratic oath; Beauchamp-Childress four principles autonomy/beneficence/non-maleficence/justice; Belmont Report 1979; informed consent; Kantian autonomy; embryo moral status; Asilomar/Cartagena genetic engineering; QALY rationing)\",\"normative ethics at the level of oaths, principles, consent and distributive justice; no formal system, verifier or SAT structure; embryo/genetic-engineering ethics framed around moral status and regulation, not computation\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; normative principles only\",\"a bioethics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + surveying/geodesy(frontier sources) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + crystallography/sleep/bioethics = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 50, part 2: crystallography / structure determination (2026-11-29)

Opened Bragg's law, the phase problem as an inverse problem, Hauptman's direct methods
(1985 Nobel), Laue diffraction, phase retrieval (Gerchberg-Saxton/HIO/SDP, ill-posed) and
protein crystallography structure solution. Structure solution is a domain-internal
inverse problem: recover electron density/Fourier phases from measured intensities under
physical constraints (positivity, atomicity, anomalous signal, iterative projection);
"constraint" means physical density, not a verifier over SAT assignments; a targeted
arXiv query for crystallographic-phase-problem NP-hardness returned nothing. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: inverse-problem difficulty
is ill-posedness, not Boolean complexity. Circle unchanged.

## Automation run 50, part 3: sleep / circadian science (2026-11-29)

Opened the 24-hour circadian oscillator and zeitgeber entrainment, the suprachiasmatic
nucleus, REM sleep (Kleitman/Aserinsky 1953), melatonin, Aschoff's rules and the Borbely
two-process Process C/Process S model. These are empirical sleep/circadian biology;
"formalization" in chronobiology means entrainment models, not formal languages or NP
verification. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: biological oscillators
are not complexity objects. Circle unchanged.

## Automation run 50, part 4: bioethics / medical ethics (2026-11-29)

Opened the Hippocratic oath, Beauchamp-Childress's four principles, the Belmont Report
(1979), informed consent, Kantian autonomy, embryo moral status, Asilomar/Cartagena
genetic-engineering ethics and QALY health-care rationing. These are normative ethics at
the level of oaths, principles, consent and distributive justice; no formal system,
verifier or SAT structure. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: normative ethics is not a
complexity construction. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
