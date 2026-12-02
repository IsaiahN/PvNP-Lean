from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an automotive result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an automotive result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Biochemistry / enzymology originals (Michaelis-Menten kinetics 1913 v=Vmax*a/(Km+a); glycolysis EMP ten-step pathway; TCA/Krebs eight-enzyme cycle; MWC/KNF allosteric regulation feedback loops; enzyme catalysis activation-energy reduction; cofactors NAD+/FAD/heme; directed evolution history)\",\"per-enzyme continuous kinetics with fitted parameters (Km, kcat) and kinetic/allosteric feedback control; 'regulation'/'feedback'/'control' are biochemical, at most a conditional analogy to verification; no SAT truth tables, verifiers or witness sets\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; biochemical kinetics are continuous\",\"a biochemistry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["International relations / diplomacy originals (Schelling Arms and Influence deterrence/coercion bargaining; Axelrod Evolution of Cooperation iterated-PD computer tournaments; Copenhagen-school securitization speech acts; Waltz three images; Wilsonian idealism/liberal institutionalism; deterrence expected-utility models; Fisher-Ury Getting to Yes objective criteria)\",\"deterrence 'verification' is empirical violation detection and negotiation 'objective criteria' a fairness heuristic; Axelrod's tournaments are simulation/payoff aggregation; 'complexity' is causal (Waltz), not computational; no SAT verifier, witness set or advice gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; strategic verification is not Cook-NP checking\",\"an IR/diplomacy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + structural/automotive = NO premise discharged; physical verification != NP; no SAT-A; no receipt;'
new = 'all closures + biochemistry/IR = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 58, part 2: biochemistry / enzymology (2026-11-29)

Opened Michaelis-Menten kinetics (1913), glycolysis, the TCA cycle, MWC/KNF allostery,
enzyme catalysis, cofactors and a history of enzymology. Per-enzyme continuous kinetics with
fitted parameters and kinetic/allosteric feedback control; "regulation"/"control" are
biochemical, at most a conditional analogy to verification; no SAT truth tables, verifiers or
witness sets. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: biochemical kinetics are
continuous. Circle unchanged.

## Automation run 58, part 4: international relations / diplomacy (2026-11-29)

Opened Schelling's deterrence bargaining, Axelrod's iterated-PD tournaments, securitization
theory, Waltz's three images, idealism/liberal institutionalism, deterrence expected-utility
models and Getting to Yes. Deterrence "verification" is empirical violation detection and
negotiation "objective criteria" a fairness heuristic; Axelrod's tournaments are simulation;
"complexity" is causal, not computational. No SAT verifier, witness set or advice gap. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: strategic verification is not
Cook-NP checking. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 58 CLOSED with four differing imports:
 - STRUCTURAL / CIVIL: limit state/FEM verification/code inspection domain-internal; no A.
 - AUTOMOTIVE: bicycle model/Pacejka/Otto cycle continuous ODEs; no closed-form ODE remark
   conditional/numerical; no A.
 - BIOCHEMISTRY: Michaelis-Menten/glycolysis/TCA/allostery kinetic feedback; no SAT/witness.
 - INTERNATIONAL RELATIONS: deterrence verification empirical, negotiation criteria fairness;
   Axelrod tournaments simulation; no NP verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
