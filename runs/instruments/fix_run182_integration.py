from pathlib import Path

# ---------- SVG fix ----------
svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = ('no known source verifies antichecker labels interactively (this cut product); conditional A only under '
       'NC1/feasible anticheckers (arXiv 1706.04582')
new = ('no known source verifies antichecker labels interactively (this cut product); + run 182 the new gate priced: '
       'sum-check soundness is formalized at S1_2+1-EXP/iEF (Khaniki FOCS 2024 - a theorem, where the static gate was '
       'the open top rung) AND its content certifies SEED-FREE in bare PV via the KPT covering-certificate form '
       '(per-protocol: algebraic roots enumerable over poly fields), the counting notch is an AXIS (refuting a '
       'PV-computable surjection) whose content IS the hard-function existence - the notch and the circuit lower bound '
       'are one wall in two vocabularies (Jerabek 2004, Krajicek 2021), and the deterministic endpoint of protocol '
       'soundness is exactly NP=coNP (Goldwasser-Sipser verbatim); conditional A only under NC1/feasible anticheckers '
       '(arXiv 1706.04582')
assert old in v, 'anchor still missing'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

# ---------- census ----------
census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 182: the new gate priced (heartbeat, 30 Nov 2026)
 - IP formalization: sum-check soundness formalized at S1_2+1-EXP / iEF (Khaniki FOCS 2024) - dearer in theory
   strength than the static gate but DISCHARGED (a theorem) where the static gate was the open top rung (NP=coNP);
   only the MA-soundness side; prover power is AKPS's named open problem.
 - NCI: the soundness content ALSO certifies seed-free in bare PV via the KPT covering-certificate form - a false
   claim forces a nonzero difference polynomial whose roots are enumerable over a poly field, so the covering map is
   p-time constructible; per-protocol (algebra-specific), not a class principle (class-level AM needs APC2).
 - Notch invariance: the notch is an AXIS (refuting a PV-computable surjection); its content IS hard-function
   existence (Jerabek 2004 equivalence; Krajicek 2021: under SAT in SIZE(n^d) tt IS a surjection) - the counting
   notch and the circuit lower bound are ONE WALL in two vocabularies; calibrated profile PV1 / APX1 / APC1.
 - Minimum randomness: the seed pool is the formalization budget; the deterministic endpoint is exactly NP=coNP
   (Goldwasser-Sipser verbatim); randomness is essential unless the collapse leaf holds.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 182 CLOSED (integration completed after an SVG-anchor fix) with four WATSON-derived rooms pricing the new
gate (IP formalization / no-counterexample interpretation / counting-notch invariance / minimum randomness):
  - THE GATE IS DISCHARGED, TWICE OVER, AT DIFFERENT LEVELS: (1) the standard #SAT formulation of sum-check
    soundness is formalized in S1_2+1-EXP / iEF (Khaniki FOCS 2024, deployed by AKPS ICALP 2024) - DEARER in theory
    strength than the static gate but an EXECUTED formalization, where the static gate (p-bounded proof system) was
    the OPEN top rung (NP=coNP); only the MA-soundness side is formalized - prover power is AKPS's named open
    problem. (2) The NCI route: the soundness CONTENT certifies SEED-FREE IN BARE PV via the KPT covering-certificate
    form - a false claim forces a nonzero degree-d difference polynomial; accepting seeds lie in Roots(h) x F^{m-1};
    the at most d roots are enumerable by brute force over a poly-size field; so the covering map (the MFRP
    certificate) is p-time constructible: a forall-Prover-exists-C-forall-seed statement in bare PV. Per-protocol
    (algebra-specific): class-level AM soundness still needs APC2 (Sipser hashing). The stamped three prices resolved:
    (a) APC1-invariance holds at the class level, (b) NCI seed-free is REALIZED for the sum-check specifically,
    (c) the standard formulation is dearer (1-EXP) because #SAT cannot be stated below it.
  - THE NOTCH IS AN AXIS, AND IT IS THE WALL: every witness-certification route that must refute a PV-computable
    surjection prices at the same notch; Je_rabek 2004: dWPHP(PV) over S1_2 is EQUIVALENT to the existence of
    exponentially-hard Boolean functions; Krajicek 2021: under SAT in SIZE(n^d) the truth-table function tt IS a
    surjection, making dWPHP unprovable in PV1 - THE COUNTING NOTCH AND THE CIRCUIT LOWER BOUND ARE ONE WALL IN TWO
    VOCABULARIES. The calibrated profile (CLOW STOC 2026): PV1 for worst-case explicit witnessing, APX1 for
    probabilistic, APC1 for surjection-crossing; LossyCode (range avoidance, TFNP) captures APC1's forall-Sigma-b-1
    fragment - avoidance is counting without counting. WPHP variants are mutually independent (Je_rabek JLC 2007) -
    the axis is a family of surjection principles, not one schema.
  - MINIMUM RANDOMNESS: the seed pool IS the formalization budget (poly pool: PV enumerable; 2^{poly} pool: dWPHP
    import; Je_rabek 2007). The deterministic endpoint is EXACTLY NP=coNP (Goldwasser-Sipser verbatim: both
    definitions collapse to NP if no coins are flipped) - the minimum-randomness question at zero randomness is the
    COLLAPSE LEAF in protocol clothing. Filters: coNP subset AM => PH collapses to Sigma2 cap Pi2 (BHZ87); AM=NP only
    under 2^{Omega(n)} nondeterministic circuit lower bounds; no unconditional minimum-randomness lower bound exists.
  - NET FOR THE O1 BUILD: the verification/provability components are now fully mapped at their cheapest levels -
    the IP-verifiable NO labels are certified twice (S1_2+1-EXP for the standard formulation; bare-PV via the KPT
    covering form for the algebraic content); what REMAINS for the build is exactly the two non-verificational
    premises: the NO-point family's circuit-hardness (run 181's open window) and the generator construction
    (P3/P4, the frontier-priced imports). The contact object's spec has no remaining unpriced formalization
    obligations.
  - Reversers: NCI read as eliminating randomness (it reformulates the seed quantifier into an existential covering
    certificate - the good seed need not be FINDABLE, which is precisely what dWPHP-failure shows); special-case PV
    formalizations claimed for general protocols; the union bound assumed in bare PV; WPHP variants conflated;
    seed-free read from seed-counting formalizations; GNI in AM read as coNP subset AM. No source constructs an
    explicit NP-verifiable (or IP-verifiable) antichecker set A over SAT truth tables for general circuits, realizes
    the ell-gap, or crosses Boolean P vs NP. Circle unchanged: one composition, eight rules, four open premises,
    no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
