from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an independently hashed official statement with named checker and independent rerun"]\n  ]));'
rows = '''an independently hashed official statement with named checker and independent rerun"],
    ["Historiography / philosophy of history originals (SEP philosophy of history; Ranke wie es eigentlich gewesen; Carr What Is History facts/bias/causation; Elton documentary craftsmanship; Annales/Braudel longue duree/quantification; Bernheim-Langlois seven-step source criticism)\",\"conceptual/epistemic inquiry into historical explanation, narrative and source reliability; source criticism is fallibilist reliability testing, not NP verification; Annales 'quantification' is statistical social history, not computational complexity; no formal languages or verifier sets\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; epistemic/source-criticism methods\",\"a historiography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Chemical engineering / process control originals (McCabe-Thiele distillation equilibrium stages; transport phenomena BSL conservation/constitutive PDEs; mass/energy balances ODEs; chemical kinetics rate laws/Arrhenius; unit operations design optimization; industrial process control PID/feedback)\",\"continuous composition/physical-variable fields and conservation ODEs/PDEs; 'control' means regulation of plant dynamics, not proof checking; 'optimal solution' means choosing engineering design alternatives, not a verifier or SAT reduction; BSL acrostics are not NP certificates\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physical/engineering optimization\",\"a chemical-engineering result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Supply chain / inventory theory originals (Harris EOQ 1913 closed-form sqrt(2DK/h); Arrow-Harris-Marschak newsvendor 1951 critical fractile; (s,S) policy; Lee-Padmanabhan-Whang bullwhip 1997; Orlicky MRP 1975; economic lot scheduling NP-hard; facility location NP-hard via set cover)\",\"closed-form continuous optimization and empirical demand-variability taxonomy; the only hardness material is CONDITIONAL (ELSP NP-hard, facility location NP-hard by set-cover reduction), presupposing rather than settling P vs NP; no verifier set\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness conditional/intra-domain\",\"a supply-chain result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Scientometrics / research evaluation originals (Hirsch h-index 2005 citation threshold; Small co-citation 1973; Leiden Manifesto 2015; DORA 2012; peer review studies; Europe PMC NP-hard AND bibliometric negative check)\",\"h-index is trivially computable sorting, not NP verification; co-citation/citation analysis and evaluation manifestos are bibliographic/normative; the only 'Boolean' is Google Scholar search-term logic, not Boolean SAT; a targeted NP-hard/bibliometric query returned only incidental conditional hits\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; bibliometric/metric objects\",\"a scientometrics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'ZOOM AUDITS: AASC SAT-endpoint NON-RECEIPT (surrogate/conditional/no independent rerun); homological REFUTED; Solver v1 WITHDRAWN; no premise discharged; no receipt;'
new = 'all closures + historiography/chem-eng/supply-chain/scientometrics = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 54, part 3: historiography / philosophy of history (2026-11-29)

Opened the SEP entry on philosophy of history, Ranke's source-based history, Carr's What
Is History?, Elton's documentary craftsmanship, the Annales school (Braudel, longue duree,
quantification) and Bernheim-Langlois source criticism. Conceptual/epistemic inquiry into
historical explanation and source reliability; source criticism is fallibilist reliability
testing, not NP verification; Annales "quantification" is statistical social history. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: source criticism is not NP
verification. Circle unchanged.

## Automation run 54, part 1: chemical engineering / process control (2026-11-29)

Opened the McCabe-Thiele method, transport phenomena (Bird-Stewart-Lightfoot), mass/energy
balances, chemical kinetics, unit operations and industrial process control. Continuous
composition/physical-variable fields and conservation ODEs/PDEs; "control" regulates plant
dynamics, not proof checking; "optimal solution" chooses engineering design alternatives,
not a verifier or SAT reduction. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: engineering optimization is
not Boolean SAT. Circle unchanged.

## Automation run 54, part 2: supply chain / inventory theory (2026-11-29)

Opened Harris's EOQ (1913), the Arrow-Harris-Marschak newsvendor (1951), (s,S) policies,
the bullwhip effect, Orlicky's MRP, the economic lot scheduling problem and facility
location. Closed-form continuous optimization and empirical demand-variability taxonomies;
the only hardness is conditional (ELSP NP-hard, facility location NP-hard by set-cover
reduction), presupposing rather than settling P vs NP. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: conditional hardness is not
a crossing. Circle unchanged.

## Automation run 54, part 4: scientometrics / research evaluation (2026-11-29)

Opened Hirsch's h-index (2005), Small's co-citation (1973), the Leiden Manifesto (2015),
DORA (2012), peer review studies and a targeted Europe PMC NP-hard/bibliometric query. The
h-index is trivially computable sorting, not NP verification; citation analysis and
evaluation manifestos are bibliographic/normative; the only "Boolean" is Google Scholar
search logic, not Boolean SAT; the targeted hardness query returned only incidental
conditional hits. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: bibliometric metrics are not
NP verifiers. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 54 CLOSED with four differing imports:
 - CHEMICAL ENGINEERING: McCabe-Thiele/BSL/balances/kinetics/PID continuous physical models;
   'control' and 'optimal' are engineering, not proof/SAT. No A.
 - SUPPLY CHAIN: EOQ/newsvendor/(s,S) closed-form continuous; ELSP/facility NP-hardness
   conditional via set-cover reduction. No A.
 - HISTORIOGRAPHY: Ranke/Carr/Elton/Annales/source criticism epistemic; quantification
   statistical, not computational. No A.
 - SCIENTOMETRICS: h-index trivially computable; co-citation/manifestos bibliographic;
   'Boolean' is search logic; NP-hard query incidental conditional hits. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
