from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

USER QUESTION (30 Nov 2026): which composition chain reproduces the entire spine?
 - ANSWER (artefact spine_composition_chain.py): a rung = state (time|space) o spectrum (ordering of bounds)
   o (gradient = deterministic | network = nondeterministic) + a bound value.
   P = time o spectrum o gradient @ poly; NP = time o spectrum o network @ poly; L/NL = space o spectrum o
   gradient/network @ log; PSPACE/NPSPACE = space o spectrum o gradient/network @ poly; EXP/NEXP = time @ exp;
   EXPSPACE = space @ exp (sealed). A SEAL = the gradient- and network-compositions over the SAME state at the
   SAME bound coincide. The containment order is the spectrum itself (log < poly < exp), plus time's history
   being written into space (DTIME(t) subset DSPACE(t)).
 - WHY THE AXES DIFFER: Fig 13 :76 "a gradient over space and one over time are different terms, because which
   state it is bonded to is part of what it is." Over space the det/nondet compositions coincide (revisitable,
   countable configurations - Savitch); over time they do not (steps consumed). Same structures, different state,
   different terms - sealed vs open strata.
 - WHAT COMPOSITION CANNOT DO: produce the BOUND as a certified fact. Bounds and the theorems that seal them are
   world results (Savitch 1970, hierarchy theorems, Immerman-Szelepcsenyi), imported with provenance. Composition
   arranges them; it does not certify them (Fig 9 :60).
 - No P=NP or P!=NP claim. No ground-certified receipt.
"""
p.write_text(s, encoding='utf-8')
print('recorded')
