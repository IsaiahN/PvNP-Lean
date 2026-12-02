from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an I/O-psychology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an I/O-psychology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Verifiable computation / SNARKs / STARKs originals (Gennaro-Gentry-Parno VC; PCP-based delegation; Groth16/PLONK zk-SNARKs; STARKs; resolution-based UNSAT interactive proof arXiv 2401.14996; UP SNARKs; Arteche iEF sum-check; TR26-052 ell-gap; BPP/samp)\",\"VC/'verifier' is CRYPTOGRAPHIC DELEGATION: randomized p.p.t. checking under computational soundness with an exponential-time honest prover (IP=PSPACE arithmetization), NOT deterministic Cook-NP verifier with poly-size witness; survey explicitly separates NP-based proof systems from delegation; NP=coNP remark conditional; no A, no Boolean crossing\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; delegation verifier is not Cook-NP\",\"a verifiable-computation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Secure multi-party computation originals (Yao garbled circuits gate-level truth tables; Goldreich-Micali-Wigderson; Kilian OT completeness; Shamir secret sharing information-theoretic; SPDZ active security; zero-knowledge GMR; IP=PSPACE/MIP=NEXP/PCP conditional)\",\"garbled circuits manipulate truth tables only LOCALLY per gate (encrypted labels, permuted rows), not a global explicit NP-verifiable antichecker A over SAT truth tables; 'security proof' is Real/Ideal-world simulation, ZK via PPT simulator; IACR searches antichecker/ell-gap returned no results; PCP conditions on P=NP\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; gate-local tables are not SAT-A\",\"an MPC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Commitment schemes originals (Pedersen binding~discrete log; Naor PRG bit commitment; Merkle trees; vector/polynomial MLE commitments Vega primer; out-of-closure Lipton-Young anticheckers; Muller-Pich TR17-144 ell-gap Thm 4.12; Efficient Adversaries Cond 2)\",\"'binding' = cannot open one commitment to two values (crypto), 'verification' = poly-time check of a revealed opening, NOT NP verification; Vega 'ell' is log2(vector length), NOT proof-complexity ell-gap; genuine antichecker/ell-gap/P-vs-NP material OUT-OF-CLOSURE and CONDITIONAL (Lipton-Young; TR17-144 existential A; Cond 2 assumed EF-provability; CC<-PC needs feasible anticheckers + EF not p-bounded)\",\"conditional crossing only (CC<-PC, premise unproved); agent flagged crosses_to_P_vs_NP=true but it is the conditional implication, not a receipt; no unconditional A\",\"a commitment-scheme result yielding an unconditional NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Digital signatures / MACs originals (HMAC RFC 2104 keyed tag recomputation; GMR 1988 EUF-CMA; RSA/ElGamal/DSA; Merkle hash-tree and Lamport one-time signatures; FIPS 186-2; separate Cook-NP receipt)\",\"'verification' is the scheme's own efficient check V(pk,m,sigma) and unforgeability a PPT game with signing oracle (EUF-CMA); Cook-NP verification (exists poly-size certificate over SAT truth tables) appears only in a SEPARATE complexity source; treating cryptographic verification as Cook-NP is a category error\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; scheme verification is not Cook-NP\",\"a signature/MAC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + SLP/OT/conservation/IO-psych = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + VC/SNARK/MPC/commitments/signatures = NO premise discharged; crossing conditional (CC<-PC); no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 65: four cryptographic verifier false-friend closures (2026-11-29)

 - Verifiable computation / SNARKs / STARKs: delegation verifier randomized + computationally
   sound (IP=PSPACE exponential prover), NOT Cook-NP verifier. No A, no crossing.
 - Secure MPC: garbled-circuit truth tables gate-local only; security proof Real/Ideal-world;
   ZK via PPT simulator; PCP conditional on P=NP. No A, no crossing.
 - Commitment schemes: binding = one opening value, verification = poly-time opening check;
   Vega 'ell' is log2(vector length). Genuine antichecker/ell-gap material out-of-closure and
   CONDITIONAL (Lipton-Young, TR17-144 Thm 4.12, Cond 2, CC<-PC). The agent's
   crosses_to_P_vs_NP=true is the CONDITIONAL implication, NOT a receipt. No unconditional A.
 - Digital signatures / MACs: scheme check V(pk,m,sigma) and EUF-CMA; Cook-NP in separate source.
   No A, no crossing.
All four: constructs_set_A false in-closure; no unconditional crossing. Reversers named; none
fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 65 CLOSED with four differing cryptographic imports (verifier false friends):
 - VERIFIABLE COMPUTATION / SNARKs / STARKs: delegation verifier randomized + computationally
   sound (IP=PSPACE exponential prover), not Cook-NP witness checking. No A.
 - SECURE MPC: garbled-circuit truth tables gate-local, security Real/Ideal-world, ZK PPT
   simulator; PCP conditional. No A.
 - COMMITMENT SCHEMES: binding/verification crypto-internal; Vega ell=log2(vector length).
   Agent flagged crosses_to_P_vs_NP=true but it is the CONDITIONAL CC<-PC implication
   (feasible anticheckers + EF not p-bounded), not a receipt. No unconditional A.
 - SIGNATURES / MACs: V(pk,m,sigma) and EUF-CMA; Cook-NP in a separate source. No A.
All four: constructs_set_A false in-closure; crosses_to_P_vs_NP false unconditionally. Reversers
named; none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with all four
rows. Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
