# Banked insight: P vs NP as a question about time

Status: banked as a *diagnostic insight*, not a proof. No P=NP/P!=NP claim.

## The insight

P vs NP, restricted to structure that exists in our records, is a question
about **time** in the following precise sense:

1. A complexity class is a snapshot: membership `L ∈ P` is evaluated at a
   polynomial time bound. The "movie" is the lineage of reductions, price
   changes, and algorithmic improvements connecting frames (reservations,
   AKS, trigraph revisions). Two snapshots never determine the runtime
   between them.
2. A *flat projection* (a class as a frozen set) discards the time
   coordinate — the ordering. That is the source of the "code smell" (the
   green/RGB vs CMYK decomposition error): comparing two frames of one movie
   and being surprised they don't match.
3. Williams' transfer is the antidote in this vocabulary: it restates the
   question as "is there a fast algorithm?" — i.e. can the film be screened
   faster — for one canonical instance (CircuitSAT). The answer's content
   is the runtime, which only exists as a property of the whole film.
4. A reading (count readout, parity readout, EXCH step) changes what
   counts as the *same frame* — the metric under which the film's runtime
   is measured. General relativity's question is whether a global metric
   (one clock) exists; ours is whether a bond (one gluing of local times,
   the χ-class bond) exists. WATSON's `T` is the gluing candidate; dial_69's
   8-way wall is the measured failure of the first gluing.
5. Flattening the projection = removing time = the flat map. The separability
   illusion is produced by the flattening, not by the territory.

## Consequence for the programme

Our frontier work is re-expressible, without loss, as: measure the film's
frame density, price the shortcut on each stratum, name the exact reading
that carries the residue. That is what mint_27-44 + dial_63-71 did. The
remaining object `Tc0OpenHyp` is the open gluing: a reading whose discarded
remainder shrinks (order-uniform bond) rather than growing super-polynomially.
