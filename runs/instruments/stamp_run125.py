from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 125 - MATCHING ALGORITHM / SHAPE FOR THE PROTO-INSTRUMENT (2026-11-29)
User instruction: use the built proto-instrument as a chance to WATSON for a matching algorithm or shape.
Question in effect terms: how does a characterised residual in one frame get matched to a frame that may
hold what it lacks? Governing lines re-opened verbatim:
 - Fig 8 :30 "outward: does another frame already hold it? The description travels. Fails by being
   sharpened into terms only we can read. Cast it in effect terms."
 - Fig 8 :29 "inward: is our representation adequate to hold it? The instrument extends access. Fails
   by refining forever on an axis that cannot carry it."
 - Fig 6 :137 "characterise what is missing in effect terms, which is the description that travels to
   a frame that may hold it."
 - Fig 6 :133-135 "what it returns is a shape rather than a name... It cannot say which primitive is
   missing, because naming it would mean already holding it."
 - Fig 10 :52 "Bring a characterised residual, never the source."
 - Fig 8 :31 "Neither answer tells you much about the other. Run them as two tracks, and never read one
   against the other."
 - Fig 9 :60 "Use filters for the budget and witnesses for the verdict."
Derived SHAPE: matching is by a characterised residual cast in effect terms, never by name or by the
source itself; the matcher must be outside the slice it grades, and the match returns a candidate frame
to search, not an answer. Four differing rooms (census-clean) test algorithms that genuinely match:
 - approximate similarity search / locality-sensitive hashing / metric embeddings (matching by a
   compressed signature, never exact identity; reversers collision, metric choice, dimension curse);
 - graph and subgraph matching / graph edit distance (matching relational structure across frames with
   different closures; reversers isomorphism that requires identical closure, edit cost authorship);
 - analogical structure mapping in cognitive science (matching relations rather than objects across
   domains; reversers surface similarity, one-shot examples, system mapping by desire);
 - information retrieval / query-document matching / ranking (matching a question to what a corpus
   holds with effect-term vocabulary; reversers query authored from the answer, shared vocabulary
   hiding different meanings, ranking mistaken for verdict).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 125 stamped')
