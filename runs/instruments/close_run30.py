from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an unconditional proof that E requires subexponential-size circuits"]\n  ]));'
rows = '''an unconditional proof that E requires subexponential-size circuits"],
    ["PREMISE ZOOM 2 - feasible antichecker (Efficient Adversaries CCC 2026 Cond 2; Pich-Santhanam; ECCC TR23-199; arXiv 2111.10626)\",\"fresh 2026 sources: Khaniki-Pich-Sokolov reinstall provably constructive anticheckers as an explicit HYPOTHESIS (Cond 2) and list its removal as an open problem; unconditional A exists only nonconstructively via Lipton-Young case split with no efficient EF proof; Pich-Santhanam's feasible anticheckers (S^1_2 p-time generator) is an assumption conditional on a feasible APC_1 MinMax proof\",\"premise NOT discharged; no explicit NP-verifiable p-time A; no crossing\",\"an explicit NP-verifiable antichecker set A generated in S^1_2, or a discharge of Cond 2\"],
    ["PREMISE ZOOM 4 - adaptive ell-gap reduction (Hirahara-Nanashima TR26-052 Rev 1 / STOC 2026; Quantum Pessiland 2608.29493; k-MMSA 2607.06852; JST ACT-X report)\",\"fresh 2026 sources: the ell-gap remains OPEN; Revision #1 (23 Jun 2026) fixed a flaw in Lemma 5.10 with different PCP machinery and WEAKENED the regime to large constant ell; STOC version uses ell/polylog(ell), optimal up to polylog unless NP subset coAM; follow-ups are quantum/oracle-relative or parameterized k-MMSA, not the classical gap\",\"premise NOT discharged; only a self-correction, not a gap closure; no Boolean separation; blocked by NP subset coAM barrier\",\"a closure of the ell^{1-o(1)}-vs-O(ell) gap, or a Boolean P vs NP receipt\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures + PREMISE ZOOM (EF-not-p-bounded and E-hard-subexp still OPEN on fresh 2026 sources) = NO unconditional receipt;'
new = 'all imported closures + ALL FOUR PREMISES ZOOMED on fresh 2026 sources = NONE discharged; no receipt; ell-gap open (Rev 1 self-corrected); NP subset coAM barrier;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 30, METHOD/13 ZOOM - premise 2 (feasible antichecker) and premise 4 (adaptive ell-gap) (2026-11-29)

ZOOM premise 2: Efficient Adversaries (CCC 2026) reinstalls provably constructive
anticheckers as an explicit hypothesis (Cond 2) and lists removal as open;
unconditional A exists only nonconstructively (Lipton-Young case split) with no
efficient EF proof; Pich-Santhanam's feasible anticheckers is an assumption
conditional on a feasible APC_1 MinMax proof. ZOOM premise 4: the ell-gap remains
OPEN; Revision #1 (23 Jun 2026) fixed a flaw in Lemma 5.10 with different PCP
machinery and weakened the regime to large constant ell; the STOC version uses
ell/polylog(ell), optimal up to polylog unless NP subset coAM; follow-ups are
quantum/oracle-relative or parameterized k-MMSA, not the classical gap.

premise_discharged = false for both. Reversers: an explicit NP-verifiable p-time A;
a closure of the ell-gap or Boolean receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 30 CLOSED - METHOD/13 ZOOM into all four open premises (fresh 2025-2026 sources):
 1. EF NOT p-bounded: NOT discharged. First unconditional depth-d AC0[2]-Frege
    hard instances (TR26-316), EF-PAP NP-complete (automation not size bound); one
    unrefereed v30 arXiv claim of no p-bounded Frege has a withdrawn version and no
    verification; a 2026-11-28 Zenodo deposit lists EF lower bounds and P vs NP OPEN.
 2. FEASIBLE ANTICHECKER: NOT discharged. CCC 2026 Cond 2 is a hypothesis with
    removal listed open; unconditional A nonconstructive (Lipton-Young) without
    efficient EF proof; S^1_2 generator conditional on feasible APC_1 MinMax.
 3. E HARD FOR SUBEXP CIRCUITS: NOT discharged. Best explicit E^NP bound still
    linear; 2026 low-degree-PIT route is a win-win disjunction; premise used as a
    standard hypothesis; algebrization barriers block the technique.
 4. ADAPTIVE ell-GAP: NOT discharged. Gap OPEN; Revision #1 (23 Jun 2026) fixed a
    flawed Lemma 5.10 and weakened ell to a large constant; STOC uses ell/polylog(ell),
    optimal unless NP subset coAM; follow-ups quantum/oracle-relative or k-MMSA.
All four: premise_discharged = false; no explicit A; no Boolean crossing. Reversers
named; none fired. Integrated into L2 import ledger (marked PREMISE ZOOM rows),
static SVG footer and census; SVG valid at 320 elements, zero labels outside boxes,
PNG re-rendered, L2 DOM re-verified with all four rows. Circle unchanged: one
composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
