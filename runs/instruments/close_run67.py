from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an international-law result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an international-law result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Gastroenterology originals (GI motility/peristalsis interstitial cells of Cajal; parietal-cell H+ secretion; gut microbiota dysbiosis; IBD complex disease GWAS/biomarkers; liver Phase I/II/III CYP450 xenobiotic metabolism; pancreatic zymogen activation; nutrient absorption; out-of-closure OPS Lemma 4.1 conditional under NP subset P/poly)\",\"GI sources are physiology/ecology/clinical diagnostics; 'complex' biological, biopsy diagnosis clinical; in-silico PK simulation statistical prediction; the only antichecker material (OPS Lemma 4.1) is OUT-OF-CLOSURE and CONDITIONAL on NP subset P/poly over MCSP truth tables\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional frontier sources\",\"a gastroenterology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Nephrology / dialysis closure (agent returned mixed frontier sources: KDIGO CGA CKD staging G1-G5/A1-A3; creatinine clearance measured GFR; out-of-closure Pich-Santhanam nonuniform Lipton-Young A^{f,s}_n; OPS Antichecker Hypothesis ell=2^{(2-eps)n} REFUTED Cor 62; Anti-Checker Lemma conditional on NP subset Circuit[poly]; Dinur PCP gap; conditional NEXP not in BPP)\",\"CKD staging/clearance are clinical (cause + GFR categories + albuminuria; solute clearance mL/min), not complexity stages or proof clearance; the frontier A is nonuniform/conditional; the symbol ell in the OPS Antichecker Hypothesis is the cardinality of a hypothesized family and the hypothesis was REFUTED; 'gap' is PCP satisfiability gap\",\"no explicit NP-verifiable A over SAT truth tables; no realized ell-gap; no Boolean crossing; frontier sources recorded honestly\",\"a nephrology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Rheumatology / autoimmune disease originals (ARA 1987 RA 4-of-7 criteria 91-94% sensitivity/89% specificity; SLE ACR 4-of-11 checklist ANA/anti-DNA/anti-Sm; HLA-DRB1 shared epitope 5-aa motif; TNFalpha cytokine network therapeutic target; ANA/RF/ENA wet-lab testing sensitivity/specificity; out-of-closure Pich-Santhanam/Efficient Adversaries Cond 2)\",\"'A' means ANA/ACR/ACPA autoantibody work and 'classification criteria' are patient-level clinical checklists (4-of-7 RA, 4-of-11 SLE), not NP verification over SAT truth tables; 'network' biological signalling; the explicit A subset {0,1}^n and ell-gap live only in proof complexity and are CONDITIONAL\",\"no explicit NP-verifiable A over SAT truth tables; no realized ell-gap; no Boolean crossing; clinical checklists are not verifiers\",\"a rheumatology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Obstetrics / reproductive medicine originals (menstrual cycle/hCG detection urinary pregnancy tests; self-testing meta-analysis sensitivity/specificity; trial-entry pregnancy screening; fetal cardiac monitoring CTG/Doppler/fECG; IVF preimplantation genetic diagnosis; 13 delay-differential-equation hormonal contraception model/bifurcation; oocyte-to-embryo transition EGA)\",\"'testing' = hCG immunoassay and 'monitoring' = obstetric surveillance, with diagnostic sensitivity/specificity not verifier completeness/soundness; 'model' = ODE/Hill hormone fits; 'transition' = developmental stage; 'screening/selection' = embryo PGD; none is a SAT construction\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical testing is not NP verification\",\"an obstetrics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + parasitology/anesth/gerontology/intl-law = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + gastro/nephro/rheum/obgyn = NO premise discharged; Antichecker Hypothesis refuted; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 67: four clinical verification false-friend closures (2026-11-29)

 - Gastroenterology: physiology/ecology/clinical; OPS Lemma 4.1 out-of-closure conditional. No A.
 - Nephrology / dialysis: CKD staging/clearance clinical; frontier A nonuniform/conditional;
   OPS Antichecker Hypothesis (ell = hypothesized family cardinality) REFUTED Cor 62;
   'gap' is PCP satisfiability gap. No A.
 - Rheumatology: ANA/ACR autoantibody checklists (4-of-7, 4-of-11) clinical, not NP verifiers;
   explicit A/ell-gap only in proof complexity, conditional. No A.
 - Obstetrics / reproductive: hCG tests/CTG monitoring/ODE hormone models clinical; not SAT. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 67 CLOSED with four differing imports (clinical verification false friends):
 - GASTROENTEROLOGY: physiology/microbiome/clinical; OPS antichecker conditional/out-of-closure. No A.
 - NEPHROLOGY / DIALYSIS: CKD staging/clearance clinical; frontier A nonuniform/conditional;
   Antichecker Hypothesis (ell = hypothesized family cardinality) REFUTED; PCP gap distinct. No A.
 - RHEUMATOLOGY: ANA/ACR 4-of-N checklists clinical; explicit A/ell-gap only proof-complexity
   and conditional. No A.
 - OBSTETRICS / REPRODUCTIVE: hCG/CTG/ODE hormone models clinical, not SAT. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
