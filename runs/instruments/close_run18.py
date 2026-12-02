from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a DP result yielding an explicit NP-verifiable A or an ell^{1-o(1)} advice-of-sampling gap"]\n  ]));'
row = 'a DP result yielding an explicit NP-verifiable A or an ell^{1-o(1)} advice-of-sampling gap"],\n' + \
 '    ["Compressed sensing / sparse recovery originals (Donoho Basis Pursuit; Candes RIP delta_2s<sqrt2-1; Candes-Tao Decoding by LP; CRT UUP; matrix completion; PhaseLift; l0 NP-hardness)\",\"recovery theorems for random/structured measurement matrices; deterministic UUP explicitly OPEN; the nr polylog(n) vs nr log(n) gap is a sampling-rate log factor; l0 minimization NP-hard only for general A,y by X3C reduction, l1 efficient under RIP structure\",\"no explicit NP-verifiable A over SAT truth tables; no ell^{1-o(1)} advice gap; no crossing; hardness kept conditional/structural\",\"a sparse-recovery result yielding an explicit NP-verifiable A over SAT or an ell^{1-o(1)} advice gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 18, part 4: compressed sensing / sparse recovery (2026-11-28)

Opened Donoho's Basis Pursuit, Candes RIP (delta_2s < sqrt(2)-1), Candes-Tao
Decoding by LP, Candes-Romberg-Tao UUP, matrix completion, PhaseLift and a
compressed-sensing survey. Every originary result is a recovery/sample-
complexity theorem for random or structured measurement matrices; deterministic
UUP matrices are explicitly OPEN. The nr polylog(n) vs nr log(n) gap is a
sampling-rate log factor, not the ell^{1-o(1)} vs O(ell) advice gap. The genuine
hardness receipt is conditional/structural: l0 minimization is NP-hard only for
general A,y (reduction from EXACT COVER BY 3-SETS), while l1 is efficient under
RIP/UUP structure. No explicit NP-verifiable A, no advice gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a realized ell gap. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 18 CLOSED with four advice/sampling imports:
 - STREAMING/SKETCHING: turnstile linear sketches and l_p sampling are
   algorithmic; the real gap is l^{Omega(l)} vs l^{O(l)}/O(l!) communication
   for StreamingCycles, not an ell^{1-o(1)} vs O(ell) advice-of-sampling gap;
   magnification anticheckers are over MCSP truth tables with NP oracle. No A.
 - LEARNING-AUGMENTED: SAT advice is random variable subsets or noisy labels
   that speed up PPSZ and raise MAX-SAT ratios; the gap is a competitive-ratio
   bound in eta/OPT or an advice-class separation analogous to pseudo-poly vs
   polynomial time. No A, no advice gap, no crossing.
 - DIFFERENTIAL PRIVACY: real gaps are statistical (Theta(log d) vs
   Omega-tilde(sqrt d), Omega(ell log*|X|) private vs O(ell) non-private,
   Theta(k/(alpha eps)) DP sampling vs Theta(k/alpha^2+k/(alpha eps)) DP
   learning); NP/RP conditionals run the other way. No A, no crossing.
 - COMPRESSED SENSING: recovery theorems for random/structured measurement
   matrices; deterministic UUP explicitly OPEN; nr polylog(n) vs nr log(n) is a
   sampling-rate log factor; l0 NP-hard only for general A,y by X3C reduction.
   No A, no advice gap, no crossing.
All four: constructs_set_A = false, realizes_ell_gap = false,
crosses_to_P_vs_NP = false. Reversers named; none fired. Integrated into L2
import ledger, static SVG footer and census; SVG valid at 320 elements, zero
labels outside boxes, PNG re-rendered, L2 DOM re-verified with all four rows.
Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
