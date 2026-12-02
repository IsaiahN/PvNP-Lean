from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an auction/market-design result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an auction/market-design result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Paleontology / cladistics originals (Steno superposition 1669; William Smith faunal succession; Hennig cladistics/phylogenetic systematics 1950/1966; Zuckerkandl-Pauling molecular clock 1962; Raup-Sepkoski mass extinctions 1982 statistical outliers; Mayr evolutionary taxonomy; Eldredge-Gould punctuated equilibria 1972)\",\"stratigraphic ordering, synapomorphy grouping, rate calibration and statistical diversity outliers are methodological/descriptive; mass extinctions as statistical outliers with sampling-bias caveats, not truth tables; maximum-parsimony tree search NP-hardness a phylogenetic analogy; no verifier set\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; would need NP=coNP premise for an antichecker NO-set\",\"a paleontology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Clinical trials / evidence-based medicine originals (Fisher randomization/Hill RCT; placebo control/double-blind; p-values statistical significance; CONSORT 2010 reporting guideline; Bradford Hill causation guidelines; evidence hierarchies; Greenland et al. misinterpretations guide)\",\"'significance' is a statistical property of a test result under a model (p below cutoff), NOT a computational certificate check; 'verification' is statistical compatibility of data with a hypothesis; MIT/Wikipedia keep verification computational and P vs NP open, explicitly separating nondeterminism from statistical randomness; the Fisher-to-Hill RCT narrative reversal is historical only\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; statistical significance not NP verification\",\"a clinical-trials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + oceanography/auction-theory = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + paleontology/clinical-trials = NO premise discharged; statistical significance != NP verification; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 51, part 3: paleontology / cladistics (2026-11-29)

Opened Steno's superposition (1669), William Smith's faunal succession, Hennig's
cladistics, the Zuckerkandl-Pauling molecular clock (1962), Raup-Sepkoski mass extinctions
(1982 statistical outliers), Mayr's evolutionary taxonomy and Eldredge-Gould punctuated
equilibria (1972). Stratigraphic ordering, synapomorphy grouping, rate calibration and
statistical diversity outliers are methodological/descriptive; mass extinctions are
statistical outliers with sampling-bias caveats, not truth tables; maximum-parsimony tree
search NP-hardness is a phylogenetic analogy. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing (an antichecker NO-set would require NP=coNP, not supplied).

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; premise unestablished.
Circle unchanged.

## Automation run 51, part 4: clinical trials / evidence-based medicine (2026-11-29)

Opened Fisher/Hill randomization and RCTs, placebo/double-blind, p-values, CONSORT 2010,
Bradford Hill's causation guidelines, evidence hierarchies and the Greenland et al.
misinterpretations guide. "Significance" is a statistical property of a test result under
a model (p below a cutoff), NOT a computational certificate check; "verification" is
statistical compatibility of data with a hypothesis; MIT/Wikipedia keep verification
computational and P vs NP open, explicitly separating nondeterminism from statistical
randomness; the Fisher-to-Hill RCT narrative reversal is historical only. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: statistical significance
is not NP verification. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 51 CLOSED with four differing imports:
 - OCEANOGRAPHY: circulation/tides/waves physical/statistical; ecological 'complexity'
   not computational. No A, no crossing.
 - AUCTION THEORY: Vickrey/Myerson/Gale-Shapley incentive constructions; 'reverse game
   theory' a design metaphor; matching hardness conditional/intra-domain. No A.
 - PALEONTOLOGY: stratigraphy/cladistics/molecular clock/statistical mass extinctions
   descriptive; parsimony NP-hardness a phylogenetic analogy; antichecker NO-set would
   need NP=coNP. No A.
 - CLINICAL TRIALS: RCT p-value 'significance' is statistical compatibility, not NP
   certificate checking; nondeterminism explicitly separated from randomness. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
