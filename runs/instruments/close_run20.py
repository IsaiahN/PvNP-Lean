from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a thermodynamics/reversibility result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a thermodynamics/reversibility result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Bioinformatics originals (Needleman-Wunsch global alignment; Smith-Waterman local alignment; maximum parsimony Foulds-Graham/Day-Sankoff; protein folding Unger-Moult; pseudoknot prediction Lyngso; Pich-Santhanam; Chen et al locality; Perez-Guijarro BPP/samp)\",\"alignment originals are polynomial DP; maximum parsimony NP-hard via X3C/Steiner; folding and pseudoknot hardness are model-relative with matching polynomial/PTAS restricted cases; the Antichecker Hypothesis is refuted; BPP/samp is a proper subset of P/poly over training sets\",\"no explicit NP-verifiable A over SAT truth tables; no ell^{1-o(1)} advice gap; no Boolean crossing; all hardness conditional\",\"a bioinformatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8').replace('not of P vs NPC.', 'not of P vs NP.')
c += """

## Automation run 20, part 1: bioinformatics (2026-11-29)

Opened Needleman-Wunsch global alignment, Smith-Waterman local alignment,
maximum-parsimony hardness (Foulds-Graham via Exact 3-Cover/Steiner),
Unger-Moult folding NP-hardness, Lyngso pseudoknot prediction, Pich-Santhanam,
Chen et al. locality and Perez-Guijarro BPP/samp. Alignment originals are
polynomial DP; parsimony/folding/pseudoknot hardness is model-relative and
conditional with matching polynomial or PTAS restricted cases. The Antichecker
Hypothesis is refuted and the only sampling-advice separation is BPP/samp
properly inside P/poly. No explicit NP-verifiable A, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended and typo fixed')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 20 CLOSED with four differing imports:
 - BIOINFORMATICS: alignment originals are polynomial DP; parsimony, folding and
   pseudoknot hardness is model-relative and conditional with matching restricted
   algorithms; the Antichecker Hypothesis is refuted; BPP/samp is a proper subset
   of P/poly over training sets. No A, no ell-gap, no crossing.
 - COMPUTATIONAL GEOMETRY: O(n log n) algorithms; the letter A is a planar separator
   side; the arrangement k-level gap is combinatorial geometry; pseudoline
   stretchability is existential-theory-of-the-reals/NP-hard. No A, no crossing.
 - SOCIAL CHOICE: Arrow's A is a set of alternatives; Dodgson's only NP witness is
   a list of k swaps; hardness via X3C conditional; Theta_2^p-complete and not
   NP-complete unless PH collapses. No A, no crossing.
 - REVERSIBLE COMPUTING: Landauer kT erasure cost; Bennett compute/copy/retrace
   reversible TM simulation; conservative logic; reversible space = deterministic
   space is a space equality. Bennett is the literal reverser of the closure, not
   of P vs NP. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
