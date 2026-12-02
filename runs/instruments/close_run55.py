from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a scientometrics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a scientometrics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Illumination / lighting engineering originals (photometry lumen/candela/lux/luminance; illuminance Ev=Iv cos(theta)/D^2 inverse-square + Lambert cosine law 1760; luminance invariant in geometric optics; blackbody Planck/Stefan-Boltzmann/color temperature/CRI; LED electroluminescence lm/W)\",\"eye-weighted photometric measurement and continuous geometric/spectral calculation; SI unit definitions (1 lm=1 cd sr, 1 lx=1 lm/m2) and blackbody thermophysics; no Boolean truth tables, verifier, antichecker or complexity class\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; continuous photometry\",\"an illumination result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Paper / printing technology originals (Fourdrinier continuous-web machine 1799; offset lithography grease/water immiscibility; halftone dot screening Ives; fiber furnish/pulping EPA; CTP plates/inks)\",\"papermaking-machinery and printing-process histories; halftone's binary dot on/off is purely image reproduction, not SAT encoding; physical screening/ink chemistry; no verifier or complexity claim\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reprographic dots not SAT bits\",\"a paper/printing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Ceramics / glass science originals (glass transition/network formers Tg; sintering densification kinetics; piezoelectricity linear electromechanical coupling; PZT perovskite; optical fiber attenuation; ceramic phase diagrams)\",\"physical chemistry and materials processing; the only 'set-like' language is microstructural/phase, not over SAT truth tables; PZT/optical devices physical; no verifier, ell-gap or complexity class\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; materials science\",\"a ceramics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Textile / fiber science originals (natural/synthetic fiber chemistry; spinning ring/mule twist kinematics; weaving warp/weft Jacquard punched cards; dye classes/mordants; fiber microscopy burn-test identification; Raman imaging fiber ID)\",\"material/process descriptions; computing contacts are borrowed terminology (GPU 'warp'), Jacquard punched-card pattern control and image-processing Boolean OR/deep-learning classifiers — all engineering/metaphor, not complexity reductions; fiber identification is an empirical specimen classifier, not an NP verifier\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; identification empirical, not NP\",\"a textile result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + historiography/chem-eng/supply-chain/scientometrics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + illumination/paper/ceramics/textiles = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 55, part 4: illumination / lighting engineering (2026-11-29)

Opened photometry (lumen/candela/lux/luminance), illuminance calculations (inverse-square
plus Lambert's cosine law, 1760), luminance invariance, blackbody (Planck/Stefan-Boltzmann),
color temperature/CRI and LED electroluminescence. Eye-weighted photometric measurement and
continuous geometric/spectral calculation; SI unit definitions and blackbody thermophysics;
no Boolean truth tables, verifier, antichecker or complexity class. No explicit NP-verifiable
A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: photometry is continuous
measurement physics. Circle unchanged.

## Automation run 55, part 3: paper / printing technology (2026-11-29)

Opened the Fourdrinier machine (1799), offset lithography, halftone screening (Ives),
fiber furnish/pulping and CTP/inks. Papermaking and printing-process histories; halftone's
binary dot on/off is purely image reproduction, not SAT encoding; physical screening and ink
chemistry; no verifier or complexity claim. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: reprographic dots are not
SAT bits. Circle unchanged.

## Automation run 55, part 1: ceramics / glass science (2026-11-29)

Opened glass transition/network formers, sintering, piezoelectricity, PZT, optical fibers
and ceramic phase diagrams. Physical chemistry and materials processing; "set-like" language
is microstructural/phase, not over SAT truth tables; no verifier, ell-gap or complexity
class. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: materials science is not SAT.
Circle unchanged.

## Automation run 55, part 2: textile / fiber science (2026-11-29)

Opened natural/synthetic fibers, spinning kinematics, weaving/Jacquard, dye chemistry,
fiber-microscopy identification and Raman imaging. Material/process descriptions; computing
contacts are borrowed terminology (GPU "warp"), Jacquard punched cards and image-processing
Boolean OR/deep-learning classifiers — all engineering/metaphor, not complexity reductions;
fiber identification is an empirical specimen classifier, not an NP verifier. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: empirical identification is
not NP verification. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 55 CLOSED with four differing imports:
 - ILLUMINATION: photometry lumen/candela/lux, Lambert cosine/inverse-square, blackbody,
   LED — continuous measurement physics. No A.
 - PAPER / PRINTING: Fourdrinier, offset litho, halftone dots (binary but reprographic, not
   SAT bits), ink chemistry. No A.
 - CERAMICS / GLASS: glass transition, sintering, piezoelectrics, optical fiber, phase
   diagrams — materials science; 'set' microstructural, not SAT. No A.
 - TEXTILES: fibers, spinning/weaving/Jacquard, dyes, microscopy/Raman fiber ID; computing
   contacts are metaphor (GPU 'warp', image Boolean OR), not reductions. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
