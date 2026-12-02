from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a red-team result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Inverse problems tomography and ill posedness originals (Hadamard existence uniqueness stability fail nullspace set valued inverse unbounded A dagger; total variation regularization actively selects piecewise constant solutions over smooth ones with same total variation a priori indistinguishable regularization functional; compressed sensing underdetermined y=Ax sparsity as prior support unknown spark NSP RIP externally imposed l0 minimization NP hard algorithmic not crossing; limited angle tomography lost Fourier cone refilled only by external training set D learning the invisible instability artifacts return when D leaves bounded class; deep microlocal reconstruction invisible singularities no measurable footprint reconstructed by inpainting network trained synthetic phantoms; observable refinement residual ambiguity exactly kernel relation injectivity on baseline class breaks degeneracy; ECCC TR23-199 feasible anticheckers open conditional; ECCC TR17-004 relativization algebrization natural proofs barriers)',
        'forward map throws away detail trip not reversible gap quantifiable as nullspace missing cone singular value decay residual ambiguity diameter; reversal requires import from outside measurements sparsity dictionary regularizer choice extra observable training set D; reversers non uniqueness instability and authored prior smuggling answer data cannot carry',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; l0 NP hardness is algorithmic classification and anticheckers remain open conditional',
        'an inverse-problem result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Forensic and archaeological reconstruction from residue originals (PLOS ONE 2024 taphonomic geological sampling filters distort understanding single lagerstatte supplies 45 percent taxa removing one deposit flips inferred history; Interpol fire debris review alkylbenzenes stable reheating PAHs indanes destroyed additional heat weathering matrix interference identical residues different burn histories reference collections ASTM E1618 classes substrate background libraries kinetic models imported; American Antiquity 2025 equifinality many different processes produce given pattern parsimony heuristic conservative use risks false negatives ranks histories does not certify; Nature 2019 archaeology fossilisation weathering erosion continental drift subduction glaciation information destroying processes like housecleaning document shredding displaced traces reappear as intrusiveness residuality noise absence informative only when evidence highly expected; Bayesian multiproxy cannot observe past behaviour or repeat experiment cannot truly test accuracy prior 0.5 only updates plausibility; provenance archives context matrix findspot associations versus chain of custody legitimacy not truth; Chen et al hardness magnification conditional no A no ell gap)',
        'forward map residue lossy no inverse only compatible reconstruction plus measured gap detail discarded reappears as noise intrusion residuality matrix interference weathering cannot recover by refining same instrument; must import context comparandum independent clock forward model of destruction; reversers taphonomic bias multiple compatible histories equifinality loss of context provenance interpreter authored narrative',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness magnification premise ledger rows not receipts',
        'a forensic-reconstruction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Chemical reversal of combustion originals (Nature Reviews Methods Primers 2023 photocatalytic water splitting back reactions H2 plus half O2 to H2O sacrificial reagents irreversibly decomposed false positives lack rigour reproducibility; Frontiers Chemistry 2022 CO2 fully oxidized thermodynamically stable chemically inert key efficient inexpensive catalyst decreasing difficulty CO2 conversion H2 from water electrolysis; Frontiers Nanotechnology 2022 modified Fischer Tropsch Fe3O4 RWGS chi Fe5C2 chain growth Co methane unless promoted K Na Mn zeolites retarget selectivity product distribution broad ASF spectrum; Chemistry LibreTexts isooctane combustion ΔG minus 4935.9 kJ mol exergy CH4 817 H2 237 only infinitely slow reversible leaves universe entropy unchanged; Nature Reviews Chemistry 2017 earth abundant catalysts water splitting cheap operation binding; arXiv 1706.04582 if P not equal NP set A in P with A intersect SAT NP complete strong backdoor size |V|^1/k findable polynomial time Theorem 3.6 improving gap to constant polylog subpolynomial gives P=NP NP subset quasi or subexp; ECCC TR23-199 anticheckers conditional)',
        'combustion one way free energy fall return requires work imported at least exergy gap plus more in practice ash closure cannot move own bound to paper closure must import new catalyst and ordered reducing power output is ASF spectrum not original; reversers thermodynamic cost catalyst specificity different product irreversibility in practice back reactions coking false positives; agent constructs_set_A true for arXiv 1706.04582 DOWNGRADED to filter conditional on P not equal NP polices boundary does not cross per Fig 9 :60 reverser_flag_notice',
        'DOWNGRADED agent true flag: A in P with A intersect SAT NP complete is conditional on P not equal NP and Theorem 3.6 shows shrinking gap would imply P=NP or subexp; no unconditional explicit NP-verifiable A; no ell-gap; no Boolean crossing',
        'a chemical-reversal result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Reversible computing and Landauer principle originals (Landauer 1961 logical irreversibility many to one requires minimal heat order kT per irreversible function dissipation standardizes signals independent exact logical history; Bennett 1973 history tape random data cannot be erased except irreversible subtle mutual redundancy machine tape may be erased reversibly backward stage turns output back into input separate copy must be made before retracing end state input plus reconstructed copy; Bennett thermodynamics review Maxwell demon essential irreversible step erasing record of measurement not measurement; Bennett 2003 information acquisition no intrinsic cost destruction has cost any deterministic computation reprogrammed reversible only if saves copy input already erased record cannot be recovered by reprogramming; Nature 2012 B erge experimental colloidal particle mean dissipated heat saturates Landauer bound long erasure cycles; Nature 1982 Wootters Zurek no cloning linearity forbids replication all quantum systems; quant ph 9911090 no deletion cannot delete one of two identical unknown states approximate fidelity 5/6 blanked 2/3 retained; Maroney 2004 logical reversibility neither implies nor implied by thermodynamic reversibility RAND destroys record with no heat detail to uncorrelated environment)',
        'erasing bit costs kT ln 2 exported to frame closure differs cost is contact term property of frame not truth table logical irreversibility not dissipation Bennett evades only by not erasing keeping history and pre copying output; discarded detail not annihilated changes closure reappears as noise; erased arrangement cannot be restored from inside same computation witness is the discarded record; reversers Landauer contact term no cloning no deletion restored copy not original cleanup presupposes intact history',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; truth table reducibility gap theorems and SAT hardness unrelated no receipt',
        'a reversible-computing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'direction outside mechanism, binding provisional, outside checker reports residue not primitive; conditional A only under NC1/feasible anticheckers;'
new = 'direction outside mechanism, binding provisional, outside checker reports residue not primitive; + inverse/forensic/chemical-reversal/reversible-computing: reversal imports a prior, catalyst or record and returns a different product; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 true flag downgraded to filter);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 123: what reversal requires from outside (WATSON derived) (2026-11-29)
User irreversibility basis: a crossing discards arrangement plus authored boundary, so a receipt cannot
be reconstructed from inside the same frame (Fig 4 :28-37, Fig 6 :23). Four differing rooms all close
negative, and one agent true flag is downgraded.
 - Inverse problems: gap measurable as nullspace, missing cone, residual ambiguity; reversal needs an
   imported prior/regularizer/training set that authors the answer.
 - Forensic: residue supports compatible histories only; discarded detail returns as noise; context,
   comparandum, independent clock and a forward model must be imported.
 - Chemical reversal: combustion is a one-way free-energy fall; reversal imports exergy and a NEW
   catalyst and returns an ASF spectrum, not the original. Agent true flag for arXiv 1706.04582
   DOWNGRADED to filter: A in P with A∩SAT NP-complete is conditional on P not equal NP.
 - Reversible computing: the discarded record is the retracing witness; Landauer cost is a contact
   term with a closure-different frame; no-cloning/no-deletion forbid the backup; restored copy differs.
Derived: reversal always needs an import from a closure that differs, and what returns is a compatible
reconstruction, not the original. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 123 CLOSED with four WATSON-derived reversal rooms (inverse problems / forensic / chemical reversal / reversible computing):
  - INVERSE PROBLEMS: Hadamard ill-posedness gives nullspace, set-valued inverse and unbounded inverse;
    the gap is the missing Fourier cone, singular-value decay and residual ambiguity diameter. Reversal
    needs an imported sparsity dictionary, regularizer J, injective observable or training set D.
    "Learning the invisible" reconstructs singularities with no measurement footprint from an authored
    prior. Reversers non-uniqueness, instability, authored prior smuggling the answer.
  - FORENSIC: the forward map original-to-residue has no inverse; only a class of compatible histories
    can be bounded and ranked. Discarded detail reappears as intrusion, residuality, matrix interference
    and weathering (Fig 13 :32). Must import context, a comparandum/reference collection, an independent
    clock and a forward model of the destruction. Reversers taphonomic bias, equifinality, lost context,
    interpreter-authored narrative. Provenance certifies custody, not truth.
  - CHEMICAL REVERSAL: combustion is a one-way free-energy fall (isooctane -4935.9 kJ/mol); return needs
    at least that exergy imported plus a NEW catalyst (Fe3O4, chi-Fe5C2, Co, zeolites) and ordered
    reducing power; output is an ASF spectrum, never the original paper. Reversers thermodynamic cost,
    catalyst specificity, different product, back reactions/coking/false positives.
    FLAG DOWNGRADE: the agent returned constructs_set_A=true for arXiv:1706.04582. Under Fig 9 :60 and
    reverser_flag_notice.md this is DOWNGRADED to a FILTER: the set A in P with A∩SAT NP-complete and
    findable backdoors is CONDITIONAL on P not equal NP, and Theorem 3.6 shows shrinking the gap would
    itself imply P=NP or NP⊆subexp. It polices the boundary; it is not a receipt.
  - REVERSIBLE COMPUTING: erasing a bit costs kT ln 2 exported to a closure-different frame — the bound
    tracks the frame, not the truth table (Maroney). Bennett uncomputes only by not erasing: keep the
    history and pre-copy the output. The discarded detail is the retracing witness. No-cloning and
    no-deletion deny the backup and delete-against-copy; approximate deletion returns a degraded copy.
Derived: reversal requires an import from a closure that differs, and what returns is a compatible
reconstruction plus a measured gap, never the original. No source constructs an explicit NP-verifiable
antichecker set A over SAT truth tables, realizes the ell-gap unconditionally, or crosses to Boolean
P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
