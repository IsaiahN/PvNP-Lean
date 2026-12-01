from pathlib import Path

# ---------- SVG fix (correct anchor: the tail after run 183's insert) ----------
svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = ('the pipeline formalize-certify now runs on our lineage; conditional A only under NC1/feasible anticheckers '
       '(arXiv 1706.04582')
new = ('the pipeline formalize-certify now runs on our lineage; + run 184 the kernel edge and the dual-object edge: '
       'enumeration certification dies between 6561 and 59049 list steps in our encoding (budget failures are not '
       'falsifications), past the edge the verdict witness must be a DUAL object - LP-dual packing measures, Farkas '
       'multipliers, hard distributions, LRAT refutations - each polynomially kernel-checkable (formalized Farkas '
       'duality, certificate pipelines), the certificate-easy NO families exist (FKO random 3CNF n 1.4, smoothed '
       'extension) but no technique certifies circuit-hardness of any of them (the explicit frontier 4n; one '
       'shallow-model claim withdrawn after the dull-distribution objection), and the invariant-extraction gap IS '
       'NP-cap-coNP versus P - factoring home, extraction equivalent to Cook-Reckhow universally, NP-hard per family, '
       'crypto-blocked for EF, with a withdrawn parity-games claim as the live failure-mode receipt; conditional A '
       'only under NC1/feasible anticheckers (arXiv 1706.04582')
assert old in v, 'anchor still missing'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

# ---------- census ----------
census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 184: the kernel's edge and the dual-object edge (heartbeat, 30 Nov 2026)
 - Kernel edge measured: enumeration certification dies between 6,561 and 59,049 list-steps in our encoding;
   four theorems kernel-certified (sat7, antichecker8, sat10, A8_dies_at_s2); budget failures are not falsifications.
 - Non-existence verdicts need DUAL objects: LP-dual packing measures / Farkas multipliers / hard distributions /
   LRAT refutations, each polynomially kernel-checkable; the subcube-cover dual for the 16-point instance is at
   most 16 rationals plus linear checks.
 - Certificate-easy NO families exist (FKO/GKM) but no technique certifies circuit-hardness of any of them; the
   restricted-NO window's price is at least the concrete-hard-instances problem.
 - The invariant-extraction gap IS NP-cap-coNP vs P (factoring's home); no uniform extraction theorem exists;
   the withdrawn parity-games claim is the live failure-mode receipt.
 - Two room flags (constructs_set_A=true contradicting their own text) DOWNGRADED per reverser_flag_notice.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 184 CLOSED (integration completed after an SVG-anchor fix) with four WATSON-derived rooms on the kernel's
edge (set-cover duality / random 3CNF circuit complexity / invariant extraction / kernel reduction cost) plus the
local Lean scaling build:
  - THE KERNEL EDGE, MEASURED: the extended LeanReceipts build certifies FOUR theorems (sat7_is_3termDNF over 128
    inputs; antichecker8 over 6,561 patterns; sat10_is_13termDNF over 1,024 inputs; A8_dies_at_s2 - the s=2 wall
    certified POSITIVELY by the covering pair *1****** / 1*******), while antichecker10 (59,049 patterns) fails at
    maxRecDepth 3M under both rfl and decide+kernel - the enumeration-certification edge sits between 6,561 and
    59,049 list-steps in our encoding. A budget failure is NOT a falsification: the Python ground still certifies
    antichecker10's statement true; the kernel check awaits the chunked-certificate pattern.
  - THE DUAL-OBJECT EDGE: for non-existence claims ("no k-cover exists") the verdict's witness must be a DUAL
    object - the set-cover ILP's dual is a fractional packing measure (at most 16 rationals + one linear check per
    candidate subcube for our instance), with the full formalization machinery existing in Lean 4 (Dvorak-
    Kolmogorov's Farkas/strong duality; leanprover/lp's untrusted-solver + kernel-checked-certificate pipeline);
    alternatives at the integrality gap: hard distributions (Kothari-RDS), discrepancy measures, LRAT refutation
    certificates (formal_ramsey's W(2,3) lower bound pattern). The proof-engineering edge (enumeration dies) and
    the combinatorial edge (duality required) are the same edge: past it, VERDICTS ARE DUALS.
  - RANDOM 3CNF: certificate-easy NO families are real (FKO 2006: poly-checkable UNSAT witnesses above m = c
    n^{1.4}; GKM22's smoothed extension below the spectral threshold) but NO technique certifies circuit-hardness
    of any of them: witness existence is orthogonal to SAT-decision circuit size; Mueller-Tzameret shows the lifts
    fail even at depth (TC0-Frege refutes what resolution cannot); the explicit frontier is 4n (TR26-260); the one
    shallow-model claim (TR25-124) was WITHDRAWN after Goldreich's dull-distribution objection. The restricted-NO
    window's price is at least the concrete-hard-instances problem (GKW: no function in P/NP/ENP known to require
    even 3.1n).
  - INVARIANT EXTRACTION: the certificate-to-invariant gap has the exact classical shape NP cap coNP versus P -
    FACTORING's home (MO 31821 census: factoring, discrete log, parity games, GI, knots, GapSVP - all
    dual-certificated, none with extractors; oracle worlds where P fails NP cap coNP via random permutations).
    Universally, extraction is equivalent to Cook-Reckhow (NP=coNP); per family it is NP-hard (Atserias-Muller);
    for EF automatization it is crypto-blocked (Krajicek-Pudlak 1998: EF not weakly automatable unless RSA
    insecure vs P/poly); and relativization is barren (Dose-Glaser: oracle worlds where NP cap coNP has NO complete
    sets). The Tseitin charge is the exception that proves the shape: a COMPLETED per-family invariant = the family
    is P-decidable = the leak. A robust NO family must have no closed-form NO-side invariant. LIVE RECEIPT of the
    failure mode: the van der Heijden parity-games P-claim (arXiv 2511.03752) withdrawn 22 Nov 2026 on a four-vertex
    counterexample.
  - FLAG DOWNGRADES (per reverser_flag_notice): two rooms returned constructs_set_A=true while their own text
    concluded no source constructs any antichecker - self-contradicting agent flags, downgraded to false/filter
    before integration.
Derived: past the kernel's enumeration edge, every verdict is a dual object; the dual objects exist as
  formalization machinery; the NO-family construction window's price is certified to be at least the concrete-hard-
  instances problem. No source constructs an explicit NP-verifiable (or IP-verifiable) antichecker set A over SAT
  truth tables for general circuits, realizes the ell-gap, or crosses Boolean P vs NP. Reversers named; none fired
  as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
