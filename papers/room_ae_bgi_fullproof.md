# ROOM AE - the BGIRSV12 Appendix-B full-proof gap (Room AA's named residue)

```
DECIDES:     if a FULL proof of Lemma B.1 exists [in BGIRSV12's expanded/journal
             text, in Gennaro-Trevisan's original full proof, or in a subsequent
             write-up of the short-description counting argument] -> register it
             and close the sketch-to-proof gap; if only the sketch exists at every
             mirror -> close as SKETCH-CONFIRMED [already banked at Run 1538],
             with the full-proof gap named as the primary's own. A = B -> do not
             run it.
HOURS:       one document pass; web reads marked NOT SEARCHED on failure.
PRIOR CASE:  Run 1538 (the sketch-confirmation), Room AA [BGIRSV12 Lemma B.1],
             Run 1535 (the named-genus find), GT00 (the style source).
ANALOGUE:    a sketch-to-proof check asks whether the primary supplies the full
             proof anywhere [actors / currency / anchor = the appendix / the
             full proof / the short-description counting argument].
LIMIT:       the sketch is the authors' own label; the check must locate a full
             proof or confirm the gap; state which version supplies it.
```

Scope line: NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class
attempted or banked; the kernel is the arbiter.

## QUESTION

Does a FULL proof of BGIRSV12's Lemma B.1 (Claim 4.14.2) exist in any version
of the primary, in GT00, or in a subsequent write-up under any vocabulary - or
is the authors' "we sketch a proof" label the final state at every mirror?

## DOMAIN CENSUS (per object, never averaged)

The DECIDES clause names three probe families; the census keeps each apart:
- **V1 - BGIRSV12 versions**: CRYPTO 2001 (LNCS, Lemma 4.16 / 4.17); ECCC TR01-057 (2001); the 2007 Harvard draft (Lemma 4.15); the 2010 author drafts (Lemma 4.16); the JACM 59(2) April 2012 journal version (Appendix B, Lemma B.1 = Claim 4.14.2).
- **V2 - GT00**: Gennaro-Trevisan, *Lower Bounds on the Efficiency of Generic Cryptographic Constructions*, FOCS 2000 - the cited "style" source; proven full proof of the random-PERMUTATION one-wayness statement (a different object).
- **V3 - subsequent write-ups**: surveys, lecture notes, theses, later papers reproving "a random injection is pseudorandom relative to itself" under other vocabulary.
Denominators: 5 web searches (exact lemma numbers, exact phrases, title+lemma combinations), all versions opened at the Appendix-B text. V3 was searched by lemma number and by exact-phrase; a full proof under materially different vocabulary is **NOT SEARCHED** (never ABSENT - Fig 1 :3).

## TETHER (figures quoted verbatim before concluding)

- **Fig 1 :3** - "So a search that finds nothing is never a proof of absence." The V3 verdict is therefore NOT FOUND, never ABSENT: the searches by lemma number and exact phrase cannot exclude a rewrite under other vocabulary.
- **Fig 2 :40-41** - "the readings never settle each other: agreement between two projections is one evidence pool, not a witness." Five versions agreeing that the text is a sketch are one corroborating pool, not a proof that no full proof exists anywhere; the gap is the primary's OWN label, which is what the verdict states.
- **Fig 6 :23** - "only an import moves the wall, so contact with a frame whose closure differs supplies the selection." GT00's full proof is an import at a differing closure (permutations, not injections); it supplies the technique's style but is not the injection lemma's own proof - a finding about one object never silently transfers (Room AA's Fig 12 :117 typing).
- **Fig 9 :19** (witness provenance, from Room AA): the counting mechanism's witness comes from the counting-over-injections frame (BGIRSV12 App. B) and the counting-over-permutations frame (GT00 Sec. 3); the provenance is named, never merged.
Strain tests: each figure applied per object (V1/V2/V3), never averaged. Fig 6 :23 was considered for the claim "GT00's full proof fills the gap" and REFUSED - different ensemble, different task (one-wayness vs pseudorandomness relative to itself), different parameters. Fig 2 :40's corroboration-seat reading was considered and REFUSED (Run 1515's split: this is a provenance finding, not a seat requiring independence).

## WORLD (opened sources, verbatim)

1. **JACM 59(2), Article 6, April 2012, Appendix B, p. 6:43** (the published journal version, the most expanded text) - verbatim:
   "In this section, we sketch a proof of the following lemma, which states that a random function is a pseudorandom generator relative to itself with high probability."
   "LEMMA B.1 (CLAIM 4.14.2, RESTATED). There is a constant delta > 0 such that ... any L >= K^2 ... D makes at most K^delta oracle queries ... G a random injective function G : [K] -> [L] ... with probability at least 1 - 2^{-K^delta} over G, |Pr_{x in [K]}[D^G(G(x))=1] - Pr_{y in [L]}[D^G(y)=1]| <= 1/K^delta."
   "We prove the lemma via a counting argument in the style of Gennaro and Trevisan's proof that a random permutation is one-way against nonuniform adversaries [Gennaro and Trevisan 2000]." The appendix then states Claim B.1.1 (a fixed set S with |S|=K^{1-5delta}, a good subset S_G) and Claim B.1.2 (every bad G has a short description of (log B) - Omega(K^{1-7delta}) bits given D, B the number of injections [K]->[L]), with abbreviated arguments ("First consider choosing both a random G ... By averaging ..."; "For starters, the description of G will contain ..."). **The journal version - the most expanded primary text - is still a SKETCH.**

2. **CRYPTO 2001 (LNCS 2139, Springer), Appendix B, Lemma 4.16 / Lemma 4.17** - verbatim: "In this section, we sketch a proof of the following lemma ..." with Claims B.1, B.2 carrying the same short-description counting. Sketch.

3. **ECCC TR01-057 (2001)** - the conference-era full text: same Appendix B, same "we sketch a proof" label. Sketch.

4. **2007 Harvard draft (obfuscate-dec07.pdf, Lemma 4.15)** and the **2010 author drafts (obfuscate.pdf / obf4.pdf, Lemma 4.16)** - same "we sketch a proof" label and the same two claims. Sketch at every intermediate version.

5. **GT00 (Gennaro-Trevisan, FOCS 2000, author-hosted PDF, 9 pages)** - opened full proof body in Room AA: a full proof, but of random-PERMUTATION one-wayness, stated as the "style" source; "injective"/"injection" absent from its text. **The style source is full; the injection lemma is not.**

6. **Bogdanov-Rosen, *Pseudorandom Functions: Three Decades Later* (ECCC TR17-113)** - opened: discusses random injective functions (Example 1) and proves a Proposition 11 (PRF XOR pairwise-independent hash is almost-always injective), but the hybrid argument's "details [are] omitted" and the statement is a CONSTRUCTION of an injective PRF, not BGIRSV12 Lemma B.1's pseudorandomness-relative-to-itself statement. Related genus, different object - REFUSED as the full proof.

7. **V3 by vocabulary**: searches for "full proof" of the lemma, for the lemma number, and for the exact phrase surfaced no write-up that proves this exact statement in full. **NOT SEARCHED** in textbooks/theses under materially different vocabulary (per Fig 1 :3, this is not a claim of ABSENCE).

## VERDICT (per object, with reversers)

- **V1 (BGIRSV12 versions)**: SKETCH at every version including the JACM journal - HELD. Reverser: a version with a complete argument beyond Claim B.1.2 (none found).
- **V2 (GT00)**: FULL PROOF of a different object - HELD, NOT TRANSFERRED. Reverser: an injection-ensemble version (GT00 has none).
- **V3 (subsequent write-ups)**: NOT FOUND under the searched vocabulary; NOT SEARCHED under other vocabulary. Status: POSSIBLY TRUE (a rewrite may exist), never EXCLUDED. Reverser: a located full proof.

**ROOM VERDICT: SKETCH-CONFIRMED (the DECIDES second horn fires).** Only the sketch exists at every opened mirror; the primary itself labels it a sketch in its most expanded (journal) text. Close as SKETCH-CONFIRMED (already banked at Run 1538); the full-proof gap is named as the primary's own and stays a paper-scale check, not a corridor-executable task. F-1/F-2/F-3 of Room AA are untouched; nothing here fires a remake trigger or fills R3.

## BETWEEN-LOOP AUDIT (six questions, in order)

1. Start: Room AA's named residue (the sketch-to-proof gap) at Run 1538's confirmation; now confirmed at every version including the journal. Residual unchanged; the gap is now typed by object (V1/V2/V3).
2. Traction: five versions quoted with the "we sketch a proof" label; GT00's full proof isolated as a different object; the Bogdanov-Rosen Proposition 11 refused as a construction, not a proof of this lemma; Fig 6 :23 and Fig 2 :40 refused as deciding.
3. Open: V3 under other vocabulary (NOT SEARCHED, never ABSENT) - a full proof, if it exists, would close the gap; the primary's own full proof does not exist at any opened version.
4. Aggregate surfaced (unbundled): the sketch label survives expansion to journal; the style source is full but the injection lemma is not; related-genus results are not proofs of this statement; a search is not an absence proof.
5. Statuses: must-remain-true - the sketch label at every opened version, the object typing, the no-transfer ruling; possibly true - a full proof under other vocabulary; excluded - GT00 as this lemma's proof, the Bogdanov-Rosen construction as this lemma's proof, any ABSENCE claim.
6. Rooms: none - the second horn fires, the room closes; the residual is a source-existence question (NOT SEARCHED vocabulary), not a search room. Forced rows done; excluded closed.

## FIVE-NAMED-FAILURES CHECK

1. Duplicate worker: none - single main-session pass (the subagent hit the upstream usage limit; escalation clause applied).
2. Two-writers law: none - only this artifact written; the main session alone stamps the record.
3. EraseDups ban: respected - no dedup across versions; V1's five mirrors kept separate.
4. Averaging: refused - V1/V2/V3 per object; no "the literature proves it" aggregate.
5. NOT FOUND as ABSENT: refused - V3 marked NOT SEARCHED under other vocabulary; Fig 1 :3 quoted.

## NEXT PIECE

Named, not run: a V3 sweep of textbooks/theses under the lemma's alternate vocabulary ("random injection is a pseudorandom generator relative to itself") before the gap is ever called closed-at-every-mirror in the strong sense; until then the honest status is SKETCH-CONFIRMED with the primary's own full-proof gap named.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
