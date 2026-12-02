from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a conformance-testing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a conformance-testing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Textual criticism / stemmatics originals (community of error implies community of origin; stemma codicum/recension Lachmann; archetype reconstruction; New Testament eclecticism ~5800 MSS/300k variants; phylogenetic automated stemmatics; maximum parsimony tree search NP-hard)\",\"the only 'reversal' is PHILOLOGICAL: recension builds a tree backward to a hypothetical original, with the hedge that archetype need not equal autograph/original and the computer does not indicate the root; maximum-parsimony NP-hardness is a phylogenetic analogy (tree optimization), not a result for Lachmannian recension and not Boolean SAT; the variant matrix is large but finite, not SAT truth tables\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reconstruction philological, NP-hardness an analogy\",\"a textual-criticism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Electromagnetics / antenna theory originals (Maxwell equations 1865; Hertzian dipole; radiation pattern/lobes/nulls and antenna reciprocity theorem; gain eta*D; waveguides TE/TM/TEM Rayleigh 1897/Schelkunoff 1937; radar cross-section MoM/FDTD/FEM; inverse scattering)\",\"classical PDE physics; antenna reciprocity (Tx far-field pattern <-> Rx sensitivity) is a PHYSICAL Tx/Rx swap in passive reciprocal media, not a reduction/verifier; inverse scattering is a physical inverse problem, not NP verification; computational remarks are numerical solver tractability only\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reciprocity physical\",\"an electromagnetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Plasma physics / fusion energy originals (Alfven MHD waves 1942 Nature; Lawson n*tau criterion 1957 and triple product; tokamak confinement safety factor q/kink modes; magnetic mirror instability Teller; inertial confinement hot-spot ignition)\",\"fluid-plasma physics and energy-balance criteria; mirror/tokamak stability analysis is physical, not computational; the only antichecker material (frontier Pich-Santhanam arXiv 2312.08163) is CONDITIONAL (EF not p-bounded + feasible anticheckers/S^1_2 proofs), not an explicit NP-verifiable A\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional frontier source recorded honestly\",\"a plasma/fusion result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + textual-criticism (recension philological reversal) = NO premise discharged; no SAT-A; no receipt;'
if old not in v:
    old = 'all closures + conformance-testing (Certificate of Conformance != NP certificate) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + textual-crit/EM/plasma (reciprocity/reconstruction physical) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 49, part 4: textual criticism / stemmatics (2026-11-29)

Opened "community of error implies community of origin," Lachmannian stemmata/recension,
archetype reconstruction, New Testament eclecticism (~5,800 MSS, ~300,000 variants),
phylogenetic automated stemmatics and maximum-parsimony NP-hardness. The only
"reversal" is philological: recension builds a tree backward to a hypothetical original,
with the hedge that the archetype need not equal the autograph/original and the computer
does not indicate the root; maximum-parsimony NP-hardness is a phylogenetic analogy, not
a result for Lachmannian recension and not Boolean SAT. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: recension philological,
parsimony NP-hardness an analogy. Circle unchanged.

## Automation run 49, part 2: electromagnetics / antenna theory (2026-11-29)

Opened Maxwell's equations (1865), the Hertzian dipole, radiation patterns/lobes/nulls
and the antenna reciprocity theorem, gain, waveguides, radar cross-section and inverse
scattering. These are classical PDE physics; antenna reciprocity (Tx far-field pattern
swapped with Rx sensitivity) is a physical property of passive reciprocal media, not a
reduction or verifier; inverse scattering is a physical inverse problem; computational
remarks are numerical-solver tractability only. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: antenna reciprocity is
physical, not a complexity reduction. Circle unchanged.

## Automation run 49, part 3: plasma physics / fusion energy (2026-11-29)

Opened Alfvén's MHD waves (1942), the Lawson n*tau criterion (1957) and triple product,
tokamak confinement, magnetic-mirror instability and inertial-confinement ignition. These
are fluid-plasma physics and energy-balance criteria; stability analysis is physical, not
computational. The only antichecker material (frontier Pich-Santhanam arXiv 2312.08163)
is conditional (EF not p-bounded plus feasible anticheckers/S^1_2 proofs), not an explicit
NP-verifiable A. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: conditional frontier source
only. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
