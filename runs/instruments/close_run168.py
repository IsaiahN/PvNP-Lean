from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a refutability-minimal-basis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Reproducible builds originals (Nix LISA04 cryptographic hashes unique paths inputs to build process component identified exactly deterministically substitution only exact derivation; reproducible builds IEEE Software trusting code not executable bit for bit regeneration correspondence; SLSA v1 provenance where when how builder id transitive closure trusted entities provenance documentation until consumer verifies; in toto steps by whom order; DDC 1004.5534 trusting trust source executable correspond only independently reproduced bit for bit; Guix functional package derivation deployable unit; RFC 6962 Merkle root attests content consistency proofs gossip attest route split view detectable)',
        'derivation constitutive identity not audit note binary detached degrades digest content without route ordering unrecoverable reversers provenance documentation hash no route unreproducible claims identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; supply chain filters',
        'a reproducible-builds result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Model checking decidability originals (Pich Santhanam Lipton Young nonuniform antichecker A f s subset truth tables NP verifiable form assumption S1 2 conditional EF not p bounded; ECCC TR23-199 feasible anticheckers open; resolution UNSAT interactive proof 2401.14996 SAT witness linear UNSAT unlikely unless NP coNP IP PSPACE verifier poly; verified UNSAT checker IJCAR 2024 soundness grammar DIMACS semantics LLVM UNSAT verdict accepted certificate completeness empirical; certifying model checkers CAV 2001 counterexample certificate by simulation proof on success independently checkable; Cousot abstract interpretation testing not proof bounded model checking not proof absence of alarms yields correctness proof timeout nontermination incorrect for absence; Monniaux completeness proof system versus search procedure timeout outcome)',
        'closure answers reachability before enumerate reachable witness counterexample unreachable proof invariant certificate unknown stays unknown reversers timeout as unreachable enumeration decision UNSAT without checkable proof',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional antichecker and ell filters',
        'a model-checking-decidability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Material provenance originals (SEP natural kinds isomerism Woehler 1827 composition insufficient classification fulminate cyanate CHNO; SEP species lineage insertion morphological similarity misleading same spatiotemporal continuous lineage; SEP reference causal chain dubbing transmission link carries reference not description; SEP names condition selecting range need not determine referent descriptivism objection; isomer Wikipedia 1827 AgCNO identical composition distinct properties; Santos 2006 Liebig Wohler dilemma same composition different properties Berzelius 1830; Twin Earth causal history determines reference not manifest description)',
        'identity formation lineage atoms bonds route artefact underdetermines which route different routes same substance same ingredients different bond reversers artefact identity formula manifest sameness lineage mere dossier name stipulation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; kind identity filters',
        'a material-provenance result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Counterfactual explanations originals (SEP counterfactuals Goodman cotenability circular background facts invoke counterfactuals; Wachter 1711.00399 smallest change closest possible world based on current decision making model without internal logic; SEP counterfactual causation Lewis dependence sufficient not necessary overdetermination Billy Suzy; van Fraassen contrast class X presupposed why question answer P rather than X because A; Freiesleben 2605.16041 XAI counterfactuals reveal neighborhood errors insufficient grounds overturn decision contestability; Chou 2103.04244 model agnostic not causal spurious correlations; Kasirzadeh 2102.05085 non manipulable social categories no truth value; Jiang 2402.01928 robustness validity compromised model change)',
        'decision reports flip shape contrast what would have to be true import needed not name held primitive reversers model computes own change metric Goodman circle non actionable minimal change counterfactual presented decision',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; XAI filters',
        'a counterfactual-explanations result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'falsification/saturated-instruments/impossibility-as-verdict/refutability-minimal-basis: install what can be violated, saturated reading is channel loss not verdict, unreachability certified over whole closure returns shape, minimality refutable from either side with indeterminacy the open case; conditional A only under NC1/feasible anticheckers'
new = 'falsification/saturated-instruments/impossibility-as-verdict/refutability-minimal-basis: install what can be violated, saturated reading is channel loss not verdict, unreachability certified over whole closure returns shape, minimality refutable from either side with indeterminacy the open case; + reproducible-builds/model-checking/material-provenance/counterfactuals: the lineage is the proof, build record constitutive not documentation, reachability decided before search with typed verdicts, identity is formation lineage, counterfactual reported as shape not decision; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 168: the lineage is the proof (30 Nov 2026)
 - Reproducible builds: derivation is constitutive identity, not documentation; hash attests content not route.
 - Model checking: closure decides reachability before search; typed verdicts witness/proof/UNKNOWN, timeout is not one.
 - Material provenance: identity is the formation lineage; isomerism shows composition alone cannot settle it.
 - Counterfactuals: a decision reports its flip as a shape, not the decision or the name of a held primitive.
Derived: the record is the term; reachability decided before search; identity is lineage; flip is a shape. Reversers
named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 168 CLOSED with four WATSON-derived lineage rooms (reproducible builds / model checking decidability / material provenance / counterfactual explanations):
  - REPRODUCIBLE BUILDS: Fig 13 :126-130 "the record is not documentation of the term. It is the term." Nix hashes all
    build inputs into the store path, so identity is the input-closure; reproducible builds establish binary/source
    correspondence only by bit-for-bit regeneration; SLSA/in-toto name the lineage as the verified object (where,
    when, how, by whom, in what order) with the border that provenance is documentation until verified; RFC 6962
    splits content (Merkle root) from route (consistency proofs). DDC is the trusted-bootstrap case. Reversers
    provenance as mere documentation, hash without route, unreproducible build claiming identity.
  - MODEL CHECKING: Fig 13 :131-134 "could this have been reached at all... Unreachable is a verdict here, not a
    silence." A closure replaces concrete executions by a finite machine-checkable object; REACHABLE returns a witness
    (counterexample checkable by simulation), UNREACHABLE returns a proof of absence (invariant/certificate), UNKNOWN
    stays UNKNOWN. Cousot: bounded model checking and nonterminating refinement are not proofs; "in absence of alarms,
    this yields a correctness proof." Verified UNSAT checkers attach soundness to an accepted certificate, down to code.
    Reversers timeout as unreachability, enumeration as decision procedure, UNSAT without checkable proof.
  - MATERIAL PROVENANCE: Fig 13 :121-130. Isomerism (Wohler 1827, Berzelius 1830) shows composition alone cannot settle
    identity (fulminate vs cyanate, CHNO isomers); species lineage decides membership over morphological similarity;
    reference is carried by a causal chain of dubbing, not a present description; Twin Earth corroborates. Two
    directions: different routes reach the same substance, and the same ingredients under a different bond are a
    different substance. Reversers artefact as identity, lineage as removable dossier, name by stipulation.
  - COUNTERFACTUALS: Fig 13 :140-141 "what could have been concluded, and what would have had to be true for the answer
    to differ"; :135 "It cannot say which primitive is missing, because naming it would mean already holding it."
    The flip is a shape (contrast + what-would-have-to-be-true + import needed), not the decision. Goodman's cotenability
    is circular; van Fraassen's contrast class is presupposed; Lewis's counterfactual dependence fails under
    overdetermination. Reversers model computing its own flip by its own metric (Wachter, "based on the current
    decision-making model"), non-actionable minimal change (non-manipulable categories), counterfactual as the decision
    (insufficient to overturn; not robust under model change).
Derived: the build record is constitutive of the term; a closure answers reachability before search with typed verdicts;
  identity is formation lineage; the counterfactual is a shape, not a decision. No source constructs an explicit
  NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP. Reversers
  named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
  No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
