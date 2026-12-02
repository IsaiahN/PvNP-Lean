from pathlib import Path

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

## WATSON ADDENDUM 4 - BOUNDARY CONDITIONS, GRADIENTS AND THE ANALOGY LINEAGE (2026-11-29)

### The finding
The four open premises are not four unrelated obstacles. They are **boundary conditions**,
each drawn on a different frame:
 - EF not p-bounded — boundary on proof systems.
 - feasible / S1_2-provable antichecker generator for SAT — boundary on what can be certified.
 - E hard for subexponential-size circuits — boundary on circuits.
 - adaptive ell-gap reduction — boundary on advice and sampling.
The CSP dichotomy (run 101) supplies a fifth, proved boundary of the same shape: the
weak-NU / Taylor polymorphism condition divides finite-domain constraint languages into
tractable and NP-complete. Its two sides are distinct IFF P not equal NP (ECCC TR04-100).
The lineage's work is therefore **boundary-hunting**, not merely algorithm-hunting.

### The analogy lineage that produced it (all secondary corroboration, never receipts)
 1. Mitochondria vs cell: component is not whole; rejected for set identity (temporal
    identity and mereology do not map to extensional set identity).
 2. Venn / three-circle diagrams: nonempty AB, AC, ABC, A-only, B-only, C-only certify
    pairwise distinctness when all eight regions are filled; P \ NP is empty by proof, so
    the premise fails for P and NP. P = NP IFF P = coNP (added to p_np_venn.html, now 24 rows).
 3. Ship of Theseus / endosymbiosis: licensed only at the epistemic level (both readings
    live); "both are the true ship" is true of the description, not of the ground.
 4. Cell fusion (syncytium / heterokaryon / synkaryon): maps onto three zoom-1 outcomes —
    separate cells, NP=coNP with two distinct witness systems, P=NP with the certificate
    distinction fused. Fungal clamp connections and croziers actively maintain separation;
    the benefit appears only under selection (Beadle-Coonradt complementation on minimal
    medium). A functional assay exists biologically: culture under double selection and
    watch the progeny (heterokaryon segregates, synkaryon breeds true).
 5. Processor analogy (single-core / multithread / multicore): functional differences are
    real and diverse workloads reveal them; but faster/smaller chips move constants, not
    exponents, and benchmarking samples distributions while the question is universal.
 6. Selection-pressure reframing: the requested object is the boundary condition under
    which a structure pays off, not a single algorithm. This matches the four premises and
    the CSP polymorphism condition. A proved boundary classifies possible regimes; which
    regime holds is still open.

### Gradient -> new Venn regions
A measurable gradient partitions an existing region. Inside NP the regions are already
named: 2-SAT and Horn-SAT in P; 3-SAT and k-SAT for all k >= 3 NP-complete; NP-intermediate
languages if P not equal NP (Ladner). The (2+p)-SAT model (fraction p of ternary clauses)
is an explicit interpolation between the P and NP-complete cases and is the concrete
version of the "new case" (AB-not-C etc.) the analogy requested.

### Generative gap (honest record)
No systematic generative transformation from a boundary condition at one stratum to a
candidate boundary at another stratum has been performed. The 320 opened closures
generate candidate *closures* by census/import, and every run records provenance and a
reverser, but the four premises were imported from the literature, not generated from a
schema. This is recorded as an open methodological gap, not as a completed step.

All analogies are filters. Only a ground-certified witness is a verdict. No receipt.
No P=NP or P!=NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record addendum appended')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Boundary-condition census addendum (2026-11-29)

The four open premises recur as boundary conditions across strata (EF/proof systems;
anticheckers/certification; E/circuits; ell-gap/advice and sampling), with the CSP
weak-NU polymorphism as a fifth, proved instance. k-SAT stratification grounded:
1-SAT trivial; 2-SAT in P via implication graph SCC in O(n+m) (Aspvall-Plass-Tarjan 1979);
3-SAT NP-complete; k-SAT NP-complete for every k >= 3 (UMD CMSC 451 lecture 17; Schaefer
1978 / ECCC TR07-029). The complexity jump is a cliff at k=3, not a ladder in k: for fixed
k the search space is exponential in the number of variables n, not in k. (2+p)-SAT
interpolates between the P and NP-complete regimes. All analogies used (cell fusion,
processors, mitochondria, Theseus, fungal selection pressure) are secondary
corroboration; none discharges a premise. No receipt.
"""
census.write_text(c, encoding='utf-8')
print('census addendum appended')
