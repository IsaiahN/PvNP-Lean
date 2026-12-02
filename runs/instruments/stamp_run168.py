from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 168 - THE LINEAGE IS THE PROOF (30 Nov 2026)
Residual from run 167: unreachability is a certificate over a closure; indeterminacy is the open case. Next un-mined
region is Fig 13's lineage-as-proof section. Governing lines re-opened verbatim from canonical Fig 13:
 - :126-130 "WHY THE LINEAGE IS THE PROOF. The array cannot be checked by inspection, so the record is what makes
   it verifiable... the order is not recoverable from the artefact. It is recoverable from the lineage. A term carries
   the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term."
 - :131-134 "The first is provenance: how did this come to be, and from what. The second is decidability: given the
   library as it stands, could this have been reached at all... Unreachable is a verdict here, not a silence."
 - :140-142 "not only what was concluded, but what could have been concluded, and what would have had to be true for
   the answer to differ. The composition is white box because the lineage is... The seed was always the seedline."
Derived SHAPE: provenance is constitutive (the build record is the object, not notes about it), and a closure can
answer reachability before search, returning a shape; the hard decision reports what could have been concluded.
Test where fields make the build history part of the object, where membership is decided without enumeration, and
where a claim reports its counterfactuals; reversers where the artefact is mistaken for its own proof.
Four differing rooms (low overlap):
 - reproducible builds and content-addressed systems (the build lineage is the artefact);
 - static analysis and model checking (decide reachability before searching; counterexamples as shapes);
 - provenance and material identity in chemistry/biology (a substance carries its formation history);
 - counterfactual explanations in decision systems (what would have to be true for the answer to differ).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 168 stamped')
