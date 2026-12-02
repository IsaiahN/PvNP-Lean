from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a game-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a game-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Metrology / measurement science originals (SI Brochure 9th ed constant-defined units; GUM/JCGM uncertainty propagation; NIST uncertainty guidance; metrological traceability calibration chain; propagation of uncertainty Jacobian/quadrature; verification as periodic equipment checking)\",\"verification/calibration are DOMAIN-INTERNAL: calibration compares a device to a traceable standard, verification is periodic equipment checking under ISO 9001/Z540, uncertainty propagation is statistical error propagation (GUM); no SAT, verifier, NP, antichecker or advice gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; term collision resolved\",\"a metrology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Reliability / safety engineering originals (fault tree analysis Watson 1962 Minuteman; FMEA MIL-P-1629 1949; reliability block diagram success/fault tree De Morgan duality; Weibull distribution 1939; probabilistic risk assessment NUREG-0492; engineering redundancy TMR voting; IEEE 1012 verification & validation)\",\"Boolean content is ordinary propositional/set logic (FTA AND/OR gates, De Morgan duality, TMR voting), not SAT verifiers; V&V verification is conformance of outputs to requirements ('Are you building it right?'), not polynomial-time witness checking; 'proof of safety' is engineering risk estimate under uncertainty\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; verification is engineering conformance\",\"a reliability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Statistical quality control originals (Shewhart 3-sigma control charts 1924; Deming PDSA cycle; NIST process capability Cp/Cpk/Cpm; acceptance sampling AQL/LTPD/OC curve MIL-STD-105; Taguchi robust design loss functions; Six Sigma DMAIC Bill Smith 1986)\",\"control charts are statistical monitoring of physical processes (Deming insisted not even a hypothesis test); acceptance sampling is statistical LOT inspection, NOT the advice-of-sampling gap; Cp/Cpk/DPMO are numerical yield summaries; no verifier, witness or SAT structure\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; acceptance sampling is statistical lot inspection\",\"a quality-control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + quality-control(acceptance sampling != advice gap) = NO premise discharged; no SAT-A; no receipt;'
if old not in v:
    old = 'all closures + metallurgy/polymer/nuclear/game-studies = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + metrology/reliability/quality-control (verification terms domain-internal) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 48, part 1: metrology / measurement science (2026-11-29)

Opened the SI Brochure (9th ed.), GUM/JCGM uncertainty propagation, NIST guidance,
metrological traceability/calibration chains, error propagation and equipment
verification. Verification and calibration are domain-internal: calibration compares a
device to a traceable standard, verification is periodic equipment checking under ISO
9001/Z540, and uncertainty propagation is statistical error propagation (GUM). No SAT,
verifier, NP, antichecker or advice gap; term collision resolved. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: measurement certification
is not computational checking. Circle unchanged.

## Automation run 48, part 2: reliability / safety engineering (2026-11-29)

Opened fault tree analysis (Watson 1962, Minuteman), FMEA (MIL-P-1629 1949), reliability
block diagrams with success/fault tree De Morgan duality, the Weibull distribution,
probabilistic risk assessment, engineering redundancy/TMR voting and IEEE 1012 V&V.
Boolean content is ordinary propositional/set logic, not SAT verifiers; V&V verification
is conformance of outputs to requirements ("Are you building it right?"), not polynomial-
time witness checking; "proof of safety" is an engineering risk estimate under
uncertainty. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: engineering conformance
is not NP verification. Circle unchanged.

## Automation run 48, part 3: statistical quality control (2026-11-29)

Opened Shewhart's control charts (1924), Deming's PDSA cycle, NIST process capability
indices (Cp/Cpk/Cpm), acceptance sampling (AQL/LTPD/OC curve, MIL-STD-105), Taguchi
robust design and Six Sigma (DMAIC). Control charts are statistical monitoring of
physical processes (Deming insisted they are not even hypothesis tests); acceptance
sampling is statistical lot inspection, NOT the advice-of-sampling gap; Cp/Cpk/DPMO
are numerical yield summaries. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: statistical lot sampling
is not the advice-of-sampling gap. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
