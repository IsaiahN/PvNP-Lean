"""
Which composition chain reproduces the entire spine?
Derivation from canonical Fig 13 (commit 7e260fa) + the world results it corroborates.

Fig 13 rules used:
  :7-26   two kinds: states (space, time, energy) and structures (spectrum, gradient, network)
  :35-37  members of a kind are distinct; adjacency is not duration; ordering is not a pathway
  :74-76  composition across kinds only; two states never bond directly; a structure's term
          depends on which state it is bonded to
  :77-90  ONE CHAIN: state -> structure -> relations -> fields -> gradients -> flows -> networks
  :110-118 each composition becomes an atom; reach closed at six; arrangements unbounded

THE CHAIN THAT REPRODUCES THE SPINE
-----------------------------------
  a rung  = state (time | space)
          o spectrum (ordering of bounds: log < poly < exp)
          o (gradient = deterministic | network = nondeterministic)
          + a bound value

  Mapping:
    P       = time  o spectrum o gradient  @ poly bound
    NP      = time  o spectrum o network   @ poly bound
    L       = space o spectrum o gradient  @ log bound
    NL      = space o spectrum o network   @ log bound
    PSPACE  = space o spectrum o gradient  @ poly bound
    NPSPACE = space o spectrum o network   @ poly bound
    EXP     = time  o spectrum o gradient  @ exp bound
    NEXP    = time  o spectrum o network   @ exp bound
    EXPSPACE= space o spectrum o (gradient|network) @ exp bound  [sealed]

  a SEAL  = the gradient-composition and the network-composition over the SAME state
            at the SAME bound give the same class.
    PSPACE = NPSPACE  (space, poly bound)  - sealed by Savitch
    EXPSPACE = NEXPSPACE (space, exp bound) - sealed by Savitch
    L = NL ?  (space, log bound)           - SUSPECTED, unproven
    P = NP ?  (time, poly bound)           - OPEN, and no seal theorem exists on the time axis

  the CONTAINMENT ORDER = the spectrum itself: log < poly < exp, and time's history
  is written into space (a t-time computation uses t space), which is why time rungs
  sit inside the corresponding space rungs at the same bound.

WHY THE TWO AXES DIFFER (Fig 13 :76)
  "A gradient over space and one over time are different terms, because which state
   it is bonded to is part of what it is." The gradient/network distinction (det/nondet)
   collapses over space because space-configurations are revisitable and countable;
   it does not collapse over time because steps are consumed. Same structures,
   different state, different terms - hence sealed vs open strata.

WHAT COMPOSITION CANNOT DO HERE
  It cannot produce the BOUND as a certified fact. The bounds (log, poly, exp) and the
  theorems that seal them are world results (Savitch 1970, time/space hierarchy
  theorems, Immerman-Szelepcsenyi), imported into the map with provenance. Composition
  arranges them; it does not certify them (Fig 9 :60).

No P=NP or P!=NP claim. No ground-certified receipt.
"""
print(__doc__)
