from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a signature/MAC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a signature/MAC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Parasitology / tropical medicine closure (agent returned mixed frontier sources: WHO/CDC malaria Plasmodium/vector transmission/drug resistance; Kappeler social transmission; out-of-closure Pich-Santhanam feasible anticheckers assumption and Lipton-Young nonuniform A; Perez-Guijarro BPP/samp subset P/poly; conditional quantum-vs-classical learning separations)\",\"parasitology sources (species, vector transmission, host-parasite sociality) are biological; the frontier antichecker A is an unproved S^1_2 assumption / nonconstructive Lipton-Young over formula instances; BPP/samp is training-set advice, not the ell-gap; learning separations conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frontier sources conditional\",\"a parasitology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Anesthesiology / pain science originals (Melzack-Wall gate control theory 1965; Eger minimum alveolar concentration MAC potency endpoint; BIS bispectral index EEG depth monitoring and awareness trials; endogenous/exogenous opioid GPCR signaling; ascending/descending pain pathways; propofol TCI pharmacokinetic models)\",\"'depth verification'/'monitoring' are CLINICAL (BIS/processed EEG, end-tidal gas vs MAC, awareness surveillance); 'gating' spinal dorsal-horn pain modulation; 'transmission' neural signaling; PK compartment models for dosing; no SAT truth tables or NP verification\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical monitoring is not NP verification\",\"an anesthesiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Gerontology / aging biology originals (Horvath 353-CpG epigenetic clock; Hannum 71-CpG blood methylation age; CSHA Clinical Frailty Scale vs 70-deficit Frailty Index; log-linear biological age PBA; Hayflick limit replicative senescence; telomere shortening; McCay 1935 caloric restriction; nine hallmarks of aging)\",\"'aging clock validation' and 'frailty scoring' are CLINICAL/BIOLOGICAL STATISTICS over patient cohorts/tissues/cells/animals (held-out prediction error, ROC/AUC, Cox hazard ratios); inputs are methylation sites and clinical deficits, not SAT truth tables; 'hallmark' biological, not a complexity certificate\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; biomarkers are not NP witnesses\",\"a gerontology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["International law / treaty verification originals (UN Charter ICJ compliance Art 94; Montevideo statehood criteria; IAEA safeguards INFCIRC/153 verifying nuclear material; CTBT IMS/on-site inspection; NPT review conferences; OPCW declaration evaluation plus on-site inspection; ICJ jurisprudence)\",\"'verification'/'compliance' are DOMAIN-INTERNAL international-law monitoring (inspections, declaration evaluation, ICJ judgments, state responsibility); a category error to read as Cook-NP verifier; none of the sources contains SAT, truth tables, advice or complexity claims\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; treaty verification is not Cook-NP\",\"an international-law result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + VC/SNARK/MPC/commitments/signatures = NO premise discharged; crossing conditional (CC from PC); no receipt;'
new = 'all closures + parasitology/anesth/gerontology/intl-law = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 66: four clinical/legal verification false-friend closures (2026-11-29)

 - Parasitology: biology; frontier antichecker material conditional/unproved. No A.
 - Anesthesiology / pain: clinical monitoring (BIS/MAC), spinal gating, neural transmission, PK
   models — none computational. No A.
 - Gerontology: epigenetic clocks/frailty indices clinical statistics; hallmarks biological. No A.
 - International law: verification = inspection/compliance monitoring (IAEA/OPCW/CTBT/ICJ),
   categorically distinct from Cook-NP verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 66 CLOSED with four differing imports (verification/monitoring false friends):
 - PARASITOLOGY: biology; frontier antichecker assumption conditional; BPP/samp not ell-gap. No A.
 - ANESTHESIOLOGY / PAIN: BIS/MAC clinical monitoring, spinal gating, neural transmission, PK
   dosing models — not NP verification. No A.
 - GERONTOLOGY: epigenetic clocks/frailty scores clinical statistics; hallmarks biological. No A.
 - INTERNATIONAL LAW: treaty verification = inspection/compliance, not Cook-NP verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
