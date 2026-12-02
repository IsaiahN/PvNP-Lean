from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a plasma/fusion result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a plasma/fusion result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Surveying / geodesy / navigation closure (agent returned mixed frontier sources: NOAA Geodesy for the Layman; geodetic datum WGS 84; triangulation Frisius 1533/Snellius 1615; least squares Legendre 1805/Gauss 1809; Gauss geodetic observations; plus frontier TR26-052/TR23-199/Efficient Adversaries)\",\"geodetic measurement (datums, triangulation, least-squares adjustment) is physical/statistical; the frontier ell-gap (TR26-052) is meta-complexity/Pessiland-scoped and conditional (unless NP subset coAM), the SAT antichecker A (Efficient Adversaries Cond 2) is a hypothesis, and Pich-Santhanam is conditional meta-mathematics; no unconditional crossing\",\"no explicit NP-verifiable A over SAT truth tables; ell-gap meta-complexity-scoped; no Boolean crossing; frontier sources recorded honestly\",\"a surveying result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + textual-crit/EM/plasma (reciprocity/reconstruction physical) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + surveying/geodesy(frontier sources) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 49, part 1: surveying / geodesy / navigation (2026-11-29)

The research agent returned mixed frontier sources alongside geodesy originals; recorded
honestly. Geodetic measurement (datums/WGS 84, triangulation, least-squares adjustment
Legendre 1805/Gauss 1809, Gauss geodetic observations) is physical/statistical; the
frontier ell-gap (TR26-052) is meta-complexity/Pessiland-scoped and conditional (unless
NP subset coAM); the SAT antichecker A (Efficient Adversaries Condition 2) is a hypothesis;
Pich-Santhanam is conditional meta-mathematics. No explicit NP-verifiable A, no
unconditional ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: frontier sources all
conditional. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 49 CLOSED with four differing imports:
 - TEXTUAL CRITICISM: recension builds a tree backward to a hypothetical original
   (philological reversal); maximum-parsimony NP-hardness a phylogenetic analogy. No A.
 - ELECTROMAGNETICS: Maxwell/dipoles/waveguides/RCS physical; antenna reciprocity a
   physical Tx/Rx swap, inverse scattering a physical inverse problem. No A.
 - PLASMA / FUSION: Alfven MHD, Lawson criterion, tokamak/mirror stability physical; only
   antichecker material (frontier Pich-Santhanam) conditional. No A.
 - SURVEYING / GEODESY: agent returned mixed frontier sources, recorded honestly;
   geodetic measurement physical/statistical; frontier ell-gap/antichecker conditional.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
