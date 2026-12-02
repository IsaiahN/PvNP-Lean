from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
old = 'which by Pich-Santhanam also requires NEXP not in P/poly"]\n  ]));'
new = 'which by Pich-Santhanam also requires NEXP not in P/poly"],\n    ["Refereeing / retraction closure (Woeginger P-versus-NP page; Wikipedia claimed solutions; Aaronson eight signs; Fortnow-Gasarch respect P v NP)","grounding rule = exact official statement + SHA-256 + checker + command + result + scope + reverser, zero sorries/axioms; consensus, polls, media, credentials and out-of-scope receipts never ground; counterexamples, holes and withdrawals demote","no surviving P=NP or P!=NP claim; 116 purported proofs catalogued, one peer-verified paper is a barrier not an answer","checker receipt for exact Boolean statement independently rerun, or an opened paper whose theorem crosses a boundary"]\n  ]));'
print('import anchor', old in s)
s = s.replace(old, new, 1)
old2 = "if(n===15)w.appendChild(s2('div','pathline','X MARKS THE SPOT — the keys are NOT found. A receipt is required; until then this page is the lineage, not the answer.'));"
new2 = "if(n===15){w.appendChild(s2('div','pathline','X MARKS THE SPOT — the keys are NOT found. A receipt is required; until then this page is the lineage, not the answer.'));w.appendChild(s2('div','note','GROUNDING RULE (refereeing closure): exact official statement + SHA-256 + checker + command + result + scope + reverser, zero sorries and zero axioms, independently rerun. Consensus, polls, media, credentials, Lean proofs of surrogates, and receipts for ETH or VP!=VNP do not ground P vs NP.'));}"
print('rung15 anchor', old2 in s)
s = s.replace(old2, new2, 1)
p.write_text(s, encoding='utf-8')
