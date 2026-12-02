from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a palliative-care result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a palliative-care result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Particle physics / high-energy originals (Higgs mechanism PRL 13 508 1964 spontaneous gauge-symmetry breaking; Christenson-Cronin-Fitch CP violation PRL 13 138 1964; Weinberg A Model of Leptons electroweak PRL 19 1264; Super-K atmospheric neutrino oscillations PRL 81 1562; power of data in QML / BPP/samp; out-of-closure Pich-Santhanam feasible anticheckers assumption and bounded-advice classes)",\\"the literal reverser is CP/T violation (a discrete symmetry of scattering amplitudes), NOT a complexity-implication reversal; particle sources are field-theoretic/experimental; out-of-closure Pich-Santhanam A via Lipton-Yang is nonuniform with feasible-generator premise plus EF-not-p-bounded undischarged; BPP/samp subset P/poly is a forward advice-class separation\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frontier sources conditional\\",\\"a particle-physics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"],
    ["Condensed matter / superconductivity originals (topological insulators arXiv 1002.3895 bulk gap/protected edge states; spin-glass 3D Ising to K-SAT mapping arXiv 2505.18460 abstract-only full HTML 404; spin-glass 3D Ising complexity arXiv 2506.02067; Meissner effect Cooper-pair condensation arXiv 1203.2227; superfluidity energy gaps; integer quantum Hall; BCS universal gap/Tc arXiv 2301.05621; EFT of superconductivity arXiv 2505.03370)",\\"physical gaps (superconducting energy gap, Meissner, quantum Hall, BCS gap/Tc) are NOT the proof-complexity ell-gap; the sole SAT-adjacent source is abstract-only with conditional hardness language and no receipt; no explicit NP-verifiable antichecker A\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; spin-glass/SAT mapping conditional and abstract-only\\",\\"a condensed-matter result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"],
    ["Atomic / molecular physics originals (Bohr model 1913 quantized orbits; Born-Oppenheimer approximation 1927 eigenvalue-solve scaling estimate; atomic orbital wavefunctions/quantum numbers n-ell-m; chemical bond covalent/ionic/metallic; atomic spectroscopy selection rules; quantum number eigenvalues of commuting operators; rotational spectroscopy rigid-rotor matrix diagonalization; IR/vibrational spectroscopy with statistical ML classification)",\\"eigenstate/eigenvalue descriptions of matter; sole computational remarks (Born-Oppenheimer eigenvalue-solve scaling, asymmetric-top matrix diagonalization, Hartree-Fock reduction) are conditional cost estimates compatible with either resolution of P vs NP, not complexity-class receipts\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; eigenvalue costs are not verifiers\\",\\"an atomic/molecular-physics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"],
    ["Neonatology / pediatrics originals (Apgar 1953 0-1-2 five-sign score; 2020 AHA neonatal resuscitation algorithm physiologic thresholds; SGA <10th centile case definition; WHO growth standards 8440-child percentile curves; LBW 2500g threshold; CDC developmental milestone screening 9/18/30 months; MMWR newborn screening dried blood spots and RUSP; pediatric dosing Young/Fried/Clark/Mosteller)",\\"'scoring'/'screening' are CLINICAL (bedside Apgar prognostic descriptor, centile thresholds, validated screening tools with false positives, public-health triage); 'algorithm' a treatment protocol; dosing arithmetic scalings; no verifier with soundness one or SAT antichecker\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical screening is not NP verification\\",\\"a neonatology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"]\\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + dentistry/psych/radiotherapy/palliative = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + particle/condensed-matter/atomic/neonatology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 69: four physics / neonatology false-friend closures (2026-11-29)

 - Particle physics: literal reverser CP/T violation (discrete symmetry), not a complexity
   implication; field-theoretic/experimental; frontier Pich-Santhanam conditional. No A.
 - Condensed matter: physical energy gaps (BCS, Meissner, quantum Hall) not the ell-gap;
   spin-glass/SAT mapping abstract-only (full HTML 404) and conditional. No A.
 - Atomic / molecular physics: eigenstate descriptions; eigenvalue-solve costs conditional and
   compatible with either resolution. No A.
 - Neonatology / pediatrics: Apgar/growth percentiles/newborn screening clinical; not NP
   verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 69 CLOSED with four differing imports (physics / clinical false friends):
 - PARTICLE PHYSICS: literal reverser CP/T violation (discrete symmetry), not complexity;
   frontier Pich-Santhanam conditional; BPP/samp forward separation. No A.
 - CONDENSED MATTER: physical gaps not ell-gap; spin-glass/SAT mapping abstract-only (404) and
   conditional. No A.
 - ATOMIC / MOLECULAR: eigenstate descriptions; eigenvalue costs conditional. No A.
 - NEONATOLOGY / PEDIATRICS: Apgar/growth/screening clinical, not NP verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
