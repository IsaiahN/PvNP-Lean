from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a semiconductor result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a semiconductor result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["General relativity / cosmology originals (Einstein field equations 1915; Schwarzschild metric 1916; Friedmann/FRW scale-factor dynamics; LIGO gravitational-wave detection 2016; Hawking area theorem/black hole thermodynamics; Hubble redshift-distance law 1929)\",\"general-covariant field equations and scale-factor cosmology are geometric/physical; LIGO matched-filter SNR and false-alarm rates are statistical significance; Bekenstein-Hawking entropy and information-loss remarks are physical/conditional on semiclassical QFT, not Boolean SAT or NP verification\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physical/conditional\",\"a relativity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Criminology / criminal justice originals (Beccaria deterrence/proportionality 1764; Durkheim anomie 1893/97; Merton strain theory 1938; FBI Uniform Crime Reports; COMPAS recidivism risk score; ProPublica Machine Bias audit; Dressel-Farid Science Advances audit)\",\"COMPAS is a proprietary weighted linear score over case variables; 'verification' in ProPublica/Dressel-Farid is empirical validation on a fixed dataset (Broward County n=7,214, AUC-ROC, t-tests, confidence intervals), categorically different from Cook-NP verification of a polynomial-size witness over all assignments; reverse-engineering a linear model is not an NP antichecker\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; risk validation statistical\",\"a criminology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Human geography / urban studies originals (von Thunen agricultural location 1826 rent formula; Alfred Weber least-cost/Fermat-Weber location 1909; Christaller central place hexagons 1933; Burgess concentric zones 1925; Hoyt sector model 1939; spatial gravity model; Stewart demographic gravitation 1947; Glass gentrification 1964)\",\"continuous spatial economics, geometric Fermat-Weber optimization and qualitative urban models; central-place operationalization is computer simulation/calibration, not complexity theory; demographic gravitation is continuous/probabilistic social physics; no SAT encoding or verifier\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; continuous/qualitative models\",\"a human-geography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + semiconductor = NO premise discharged; hardware scaling not class separation; no SAT-A; no receipt;'
new = 'all closures + relativity/criminology/human-geography = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 46, part 1: general relativity / cosmology (2026-11-29)

Opened Einstein's field equations (1915), the Schwarzschild metric (1916), Friedmann/
FRW scale-factor dynamics, LIGO gravitational-wave detection (2016), Hawking's area
theorem and black hole thermodynamics, and Hubble's redshift-distance law (1929).
General-covariant field equations and scale-factor cosmology are geometric/physical;
LIGO matched-filter SNR and false-alarm rates are statistical significance;
Bekenstein-Hawking entropy and information-loss remarks are physical and conditional
on semiclassical QFT, not Boolean SAT or NP verification. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; physical/conditional.
Circle unchanged.

## Automation run 46, part 3: criminology / criminal justice (2026-11-29)

Opened Beccaria's deterrence, Durkheim's anomie, Merton's strain theory, FBI Uniform
Crime Reports, the COMPAS recidivism score and the ProPublica/Dressel-Farid audits.
COMPAS is a proprietary weighted linear score over case variables; "verification" in
the audits is empirical validation on a fixed dataset (n=7,214; AUC-ROC, t-tests,
confidence intervals), categorically different from Cook-NP verification of a
polynomial-size witness over all assignments; reverse-engineering a linear model is
not an NP antichecker. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: statistical validation
is not NP verification. Circle unchanged.

## Automation run 46, part 4: human geography / urban studies (2026-11-29)

Opened von Thunen's agricultural location, Weber's least-cost/Fermat-Weber problem,
Christaller's central places, Burgess's concentric zones, Hoyt's sector model, the
spatial gravity model, Stewart's demographic gravitation and Glass's gentrification.
These are continuous spatial economics, geometric optimization and qualitative urban
models; central-place operationalization is simulation/calibration, not complexity
theory; demographic gravitation is continuous/probabilistic social physics. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; continuous/
qualitative models. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
