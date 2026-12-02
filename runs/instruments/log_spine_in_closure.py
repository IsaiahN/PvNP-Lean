from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

USER CORRECTION (30 Nov 2026): the brute-force check was run wrong, and the user caught it.
 - FLAW 1: my enumeration paired compositions only with the six atoms. Fig 13 :107-109 says "each becomes an
   operand for the next, alongside the six and every link already made" — compositions compose with compositions.
   The closure was artificially shallow.
 - FLAW 2: I searched for LABELS ("PSPACE") when spine rungs are SHAPES: state o structure o bound.
 - ANSWER: the spine IS inside the composition closure. At depth 1 already: time+spectrum (ordering over time),
   space+spectrum (ordering over space), time+gradient and space+gradient (spendable differences). A time rung is
   (time o spectrum) + a bound -> DTIME(t); a space rung is (space o spectrum) + a bound -> DSPACE(s). The seals are
   where the bound family absorbs the round trip. Fig 13 :76 is why time rungs and space rungs are different
   compositions and different strata: which state the structure is bonded to is part of what it is.
 - The earlier "no ledger/spine terms recreatable" result stands only for LABEL STRINGS (a weak, near-definitional
   check); it does NOT show the spine is absent from the closure. The structural reading supersedes it.
 - Background: compositions_vs_spine.py running the corrected full enumeration to depth 4.
 - No P=NP or P!=NP claim. No ground-certified receipt.
"""
p.write_text(s, encoding='utf-8')
print('correction recorded')
