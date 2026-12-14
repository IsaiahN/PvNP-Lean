# WATSON loop: Geometric Complexity Theory (GCT)

Read-only loop. No builds, no record edits, no commits. No claim about the truth value of the
flagship question is made anywhere below; the question is named only to locate the approach.

---

## QUESTION

**In effect terms.** GCT's claim has exactly the shape a hardness proof needs: an *invariant of a
class* together with a *violator*. Concretely, for the determinant orbit closure
Ω_n = closure(GL_{n²}·det_n) and the padded-permanent orbit closure
Z_{n,m} = closure(GL_{n²}·X₁₁^{n-m}·per_m), GCT seeks

- an **invariant** of Ω_n (its coordinate ring C[Ω_n], with multiplicities), and
- a **violator** λ (an irreducible GL_{n²}-representation) whose multiplicity in C[Z_{n,m}]
  exceeds its multiplicity in C[Ω_n].

If such a λ exists, Z_{n,m} ⊄ Ω_n, hence dc(per_m) > n, hence a lower bound on determinantal
complexity. So the effective question the loop decides is:

> **Does GCT supply a term φ\* (a separating invariant) plus a witness λ at polynomial padding,
> and is that move a MINT or an IMPORT in the Tether's terms?**

This is the Tether's own demand read in a complexity-theory domain: an invariant of a class, and
a point that violates it. The figures impose three further conditions on such a pair:
the invariant must not be a quantity the frame also produces (Fig 1 :27); the residual must be
kept per slot, not aggregated (Fig 1 :19-20); and the verdict must come from the ground, not from
a filter (Fig 9 :60).

---

## DOMAIN CENSUS

**R, as GCT leaves it.** The residual is the gap between C[Ω_n] and C[Z_{n,m}], read per irreducible
λ and per degree d. It is a two-argument comparison (permanent-frame ring vs determinant-frame ring)
indexed by a slot λ.

- **arity** · binary at the top (two orbit closures / two coordinate rings), with λ the slot index;
  per λ the comparison is a threshold relation between two integers (multiplicities) — the
  comparison bond, not conjunction (Fig 12 :85-89).
- **symmetry** · GL_{n²}(C) acts on both rings; partitions carry conjugation symmetry λ↔λ′; the two
  polynomials differ exactly by the S_m sign character (det = Σ sgn(π)·∏X, per = Σ ∏X), which is the
  symmetry the orbit-closure formulation is built to absorb; the padding X₁₁^{n-m} fixes a line.
- **scale** · (m, n, d) with n > m. The no-go regime is n ≥ m²⁵. The target is n = m^c for fixed c,
  for infinitely many m.

**Domains, by actors / currency / anchor** (Fig 4 :20: "Only the actors, the currency and the anchor
change"):

| domain | actors | currency | anchor |
|---|---|---|---|
| 1 · orbit-closure geometry | varieties Ω_n, Z_{n,m} | inclusion / defining equations | the restriction surjection C[Ω_n] → C[Z_{n,m}] |
| 2 · representation theory of GL_{n²} | irreducibles λ (partitions) | multiplicities (plethysm / Kronecker coefficients) | Schur's lemma + the semigroup property |
| 3 · algorithmic | Noether normalisation, LR-nonvanishing routines | polynomial time | "efficient algorithm" |
| 4 · barrier / obstruction | occurrence vs multiplicity obstructions | existence of a separating λ | the proven impossibility theorems |

The anchor in domain 1 is the only one that does not move: the surjection exists exactly when
Z ⊆ Ω. Domain 2's multiplicities are the readings of that surjection. Domain 4 is where the
verdicts have so far landed.

---

## TETHER

Primary. The four candidate figures are read separately and each verdict is kept separate.

### Fig 6 — closure / reachability

> "MINT composes inside the closure and can never add an atom." (Fig 6 :21)

> "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom
> is what expands the closure." (Fig 6 :22)

> "No frame escapes its own closure. The bound moves only on contact with a frame whose closure
> differs." (Fig 6 :23)

> "Import from a live peer is debited against that frame's independence. A wrong atom costs more
> than starting from primitives." (Fig 6 :24)

> "Which is why some unreachability is depth and some is genuine absence, and from inside the frame
> the two look the same." (Fig 6 :27)

**Reading.** GCT searches for a λ inside the representation theory of GL_{n²} that the frame already
holds. A multiplicity gap, if found, is a composition of existing atoms (irreducibles already in the
closure) and therefore a MINT, not an IMPORT: it cannot add the atom that certifies separation.
The atom that would certify "Z ⊄ Ω" as a *verdict* is imported from outside the instrument, or not
at all. Fig 6 :27 is the exact statement of GCT's epistemic position: depth (no gap at this size)
and genuine absence (no gap at any size) look identical from inside.

**Verdict (Fig 6).** The move is a MINT inside one frame's closure. It can reach a gap; it cannot
mint the certificate of separation. Also "the only operator that moves the wall" is IMPORT
(Fig 6 :14) — so any genuine progress must import an atom (a new invariant-theoretic idea), not
search harder.

**Strain.** Fig 6's closure is closure(Γ), the compositional reach of a *term library*; GCT's
closure is the Zariski closure of a group orbit. The line governs *reachability cannot escape the
acting frame* in both, but the object is a variety, not a library. I take the reachability reading
and mark the rest as analogy.

### Fig 2 — ground / independence

> "An anchor is whatever settles the question and does not change its answer because of what any
> frame thinks." (Fig 2 :29-30)

> "Independence, between two frames, is how little they draw on the same evidence." (Fig 2 :31)

> "The anchor must not update." (Fig 2 :33)

> "Alignment is triangulation, not negotiation. A mirror cannot correct you." (Fig 2 :35)

> "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames
> share an evidence pool" (Fig 2 :40)

> "Buy independence in proportion to the cost of being wrong." (Fig 2 :42)

**Reading.** The permanent frame and the determinant frame are read through the *same* instrument:
both multiplicities are bounded using the same rectangular Kronecker coefficients (BIP §1(b),
below). They share an evidence pool. Under Fig 2 :40, agreement between them is worthless for a
verdict; and by the same line, their *disagreement* at the level of that shared instrument is not
yet a verdict either. The anchor that could settle it is the mathematical proof that the gap exists
for infinitely many m at n = m^c, and that anchor has not been produced. The mirror (a
representation-theoretic reading of both) cannot correct itself.

**Verdict (Fig 2).** The comparison is one instrument reading two objects, not two independent
frames agreeing. It is admissible as a *convention* (a shared language for the comparison) and not
as a *verdict*. Cost of being wrong is the whole program, so Fig 2 :42 asks for the maximum
independence purchase — a second, independent instrument.

**Strain.** Fig 2 governs epistemic frames and their evidence pools; coordinate rings are not
frames. The reading is: the *instrument* is the frame, and the Kronecker upper bound is literally
one evidence pool. That part is exact, not analogy.

### Fig 12 — arrangement / bond

> "A set of ingredients is not one. The bond is the rest of the information, and it is the half
> nothing was recording." (Fig 12 :5)

> "A bond is the typed relation between two operands. There are seven, they are not interchangeable,
> and which one holds is not recoverable from the operands. A recipe that names only its
> ingredients has recorded half of itself." (Fig 12 :46-47)

> "Symmetry is what decides whether an arrangement is a new thing." (Fig 12 :92)

> "The arrangement is the substance." (Fig 12 :94)

> "A bond costs what it could have been, and nothing more." (Fig 12 :99)

**Reading.** Occurrence obstructions are *ingredients*: the list of which irreducibles appear.
Multiplicity obstructions are the *arrangement*: how many copies, i.e. the bond. The shift from
occurrence to multiplicity is exactly Fig 12's shift from the flat formula to the priced bond
(collapse 6). Occurrence records the ingredients and not the arrangement; multiplicity is the
arrangement. Fig 12 :92 also explains why conjugation symmetry matters to which λ count as "new".

**Verdict (Fig 12).** Occurrence is the flat formula and multiplicity is the bonded one. So the
occurrence no-go (below) is a no-go about the *flat* reading only, and says nothing about the
bonded reading. This is the strongest positive reading in the loop: the program's remaining
instrument is the one the figure says carries the missing half of the information.

**Strain.** Fig 12's price is description length in bits (Rissanen), not a multiplicity count. The
mapping occurrence→ingredients, multiplicity→arrangement is a reading, admissible but not a
verdict. Multiplicity is a *count*, not a typed relation; whether it behaves like a bond (symmetric?
priced logarithmically?) is not established by the figure.

### Fig 14 — complementarity / reading

> "Every reading composes the web with the reading term, and every composition is lossy. The
> projection is never the web: indiscernibility is not identity, and the lineage is kept even when
> the copy is perfect." (Fig 14 :57-58)

> "The difference lives in the reading, not in the nodes: the two projections are the same web, and
> the complementarity is the instruments' independence." (Fig 14 :87-88)

> "The readings are jointly covering and individually manifesting; the arrangement selects which
> manifests." (Fig 14 :130)

> "Partial complementarity theorems, in any domain's own language: named setups proven unable to
> hold the two readings at once. The complete statement is what is open; a collapse would be a
> composition holding both readings in one pass, and a completion its proven non-existence."
> (Fig 14 :145-146)

> "a composition holding two readings in one pass at preserved cost would end the duality; its
> proven non-existence would complete it." (Fig 14 :151)

> "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness
> is always imported." (Fig 14 :152)

> "projections are never verdicts: filters for the budget, witnesses for the verdict." (Fig 14 :157)

**Reading.** The multiplicity comparison is a *projection*: a reading of the coordinate ring under one instrument. The no-go theorems are, in the figure's exact phrase, *partial complementarity
theorems*: named setups proven unable to hold two readings at once. Fig 14 :151 is GCT's open
question stated verbatim: either a composition holds both readings in one pass at preserved cost
(the duality ends), or its non-existence is proven (the duality completes). Neither is readable
from inside one instrument.

**Verdict (Fig 14).** GCT is a complementarity program, and its no-go results are its partial
instances. The complete statement is open. The program cannot self-certify; any completion must
import a witness.

### Strain summary

Fig 6 governs reachability of a term library (object: variety closure in GCT). Fig 2 governs
epistemic independence (object: an instrument, which is exact here). Fig 12 governs the meaning and
price of a composition (object: multiplicity as a count, which is a reading). Fig 14 governs
readings and projections (object: a representation-theoretic reading, which fits best). Verdicts are
kept separate above; they agree on the shape (a mint inside one instrument, a witness owed from
outside) and differ in what each licenses.

---

## WORLD

Secondary. Only sources actually opened are quoted.

**The formulation.** BIP (below) state the GCT setup: for n > m, Z_{n,m} is the orbit closure of
the padded permanent, and "if X₁₁^{n-m} per_m is contained in Ω_n, then Z_{n,m} ⊆ Ω_n". Valiant's
determinantal complexity dc(f) is the smallest n with f a determinant of an n×n matrix of affine
linear forms; the permanent-versus-determinant conjecture is the statement that dc(per_n) grows
superpolynomially. The Mulmuley–Sohoni conjecture (BIP Conjecture 1.2): for all c ≥ 1,
X₁₁^{m^c−m} per_m ∉ Ω_{m^c} for infinitely many m. The *occurrence* conjecture (BIP Conjecture 1.3):
for infinitely many m there is a λ occurring in C[Z_{m^c,m}] but not in C[Ω_{m^c}].

**The 2016 no-go.** Bürgisser, Ikenmeyer, Panova, *No occurrence obstructions in geometric
complexity theory*, J. Amer. Math. Soc. 32 (2019) 163–193; arXiv:1604.06431. Abstract:

> "We prove that this approach is impossible. However, we do not rule out the general approach to
> the permanent versus determinant problem via multiplicity obstructions as proposed by Mulmuley
> and Sohoni."

Theorem 1.4 (verbatim): "Let n, d, m be positive integers with n ≥ m²⁵ and λ ⊢ nd. If λ occurs in
C[Z_{n,m}], then λ also occurs in C[Ω_n]. In particular, Conjecture 1.3 is false." And, before it:
"Unfortunately, this conjecture is false! This is the main result of this work." On the weaker model:
"So we obtain the dramatic result that the strategy of occurrence obstructions cannot even be used
in the weaker model of PS_n against padded polynomials." The paper's own scope note: their result
"rules out the possibility of proving the Conjecture 1.2 via occurrence obstructions, there still
remains the possibility that one may succeed so by comparing multiplicities."

Earlier asymptotic exclusions are also stated in that paper: moment-polytope methods are ruled out
for Kronecker coefficients, and Kumar (assuming the Alon–Tarsi conjecture) ruled out asymptotic
considerations for the GCT coefficients.

**Multiplicity is not dead.** Dörfler, Ikenmeyer, Panova, *On geometric complexity theory:
Multiplicity obstructions are stronger than occurrence obstructions*, ICALP 2019; arXiv:1901.04576.
Abstract: "The existence of such strong occurrence obstructions has been recently disproven in
2016 in two successive papers, Ikenmeyer-Panova (Adv. Math.) and Bürgisser-Ikenmeyer-Panova
(J. AMS). This raises the question whether separating group varieties via representation theoretic
multiplicities is stronger than separating them via occurrences. This paper provides for the first
time a setting where separating with multiplicities can be achieved, while the separation with
occurrences is provably impossible." Their setting is the Chow variety versus a secant of the
Veronese variety.

**The program's own estimate.** Wikipedia, *Geometric complexity theory* (read 2026-12-14): "The
approach is considered by some to be the only viable currently active program to separate P from
NP. However, Ketan Mulmuley believes the program, if viable, is likely to take about 100 years
before it can settle the P vs. NP problem." It also notes the approach's appeal: it is argued to
avoid the relativization and natural-proof barriers.

**A 2026 preprint, flagged.** Hexagon hexagon:2612.00479v1, *Multiplicity gaps and degree bounds in
Mulmuley and Sohoni's permanent–determinant program* (Dec 2026). Its abstract: "Bürgisser,
Ikenmeyer, and Panova excluded occurrence obstructions at polynomial padding and left multiplicities
open. These results concern full multiplicities and do not provide a superpolynomial complexity
separation." Its metadata states "Primarily AI-generated text", "no human has checked them",
"nothing is formalized here." I record it as a *pointer*, not a receipt: under Fig 10's unauthored
rule I cannot bank it as a mint.

---

## TRIANGULATE

Figures' verdict first, then the world relative to it. A conflict would send the loop back to the
census, never flip the verdict.

| figure | figures' verdict | world | relation |
|---|---|---|---|
| Fig 6 (closure) | a mint inside the closure cannot add the certifying atom; depth vs absence indistinguishable from inside | BIP prove the occurrence instrument cannot separate (a no-go, not a failure to find); multiplicity left open | **corroborates** |
| Fig 2 (ground) | one instrument reading two objects is a convention, not a verdict; anchor must not update | BIP bound both multiplicities by the same Kronecker coefficients; the anchor (a proof at n = m^c) has not been produced | **corroborates** |
| Fig 12 (bond) | occurrence is the flat formula; multiplicity is the bonded arrangement carrying the missing half | DIP: multiplicity separates where occurrence provably cannot | **corroborates** |
| Fig 14 (reading) | no-go results are partial complementarity theorems; the completion is open and cannot self-certify | BIP is exactly a partial complementarity theorem (constructivity vs largeness); multiplicity comparison is the open completion | **corroborates** |

**Where the world is silent.** Whether a multiplicity obstruction exists at polynomial padding for
infinitely many m. No opened source decides it; BIP explicitly leave it open; the 2026 preprint
claims gaps but is unchecked. The figures predict precisely this: it is a genuine reachability
question not decidable from inside one instrument (Fig 8 :39, Fig 14 :152). Silence, consistent.

**Where the world is in tension.** The 2026 preprint's claims of explicit multiplicity gaps would,
if true, be a positive datum for domain 2. They are AI-generated and human-unchecked, and they
explicitly claim no separation of complexity classes. Under Fig 10's unauthored rule and Fig 9's
"witnesses for the verdict", they are inadmissible as receipts. Not a conflict with the figures; a
candidate that has not passed the ground.

No opened source conflicts with the figures' verdicts.

---

## THE LEGO LIST

The question narrowed to its smallest pieces. Each piece is HELD (exists, with a receipt), OWED (a
mint, named), or UNREACHABLE (a verdict under a named reading).

**HELD**

| piece | receipt |
|---|---|
| the orbit-closure formulation: Z_{n,m} ⊆ Ω_n ⟹ dc(per_m) ≤ n | BIP §1 |
| Ω_n is a GL_{n²}-module variety; C[Ω_n] is multiplicity-graded | BIP §1(a) |
| K_n(λ) ≤ k_n(λ): GCT coefficients are bounded by rectangular Kronecker coefficients | BIP §1(b) |
| the semigroup property: λ, μ occurring ⟹ λ+μ occurring in C[Ω_n] | BIP Lemma 2.2 |
| occurrence obstructions cannot separate, at n ≥ m²⁵ (this is also the next table's entry) | BIP Thm 1.4 |
| multiplicity can be strictly stronger than occurrence, in one setting (Chow vs secant Veronese) | DIP abstract |

**OWED (a mint, named)**

| piece | why it is not yet a receipt |
|---|---|
| a λ with mult_λ(C[Z_{n,m}]) > K_n(λ) at n = m^c, infinitely many m | the central open mint; no proof |
| actual values (not just upper bounds) of the GCT coefficients K_n(λ) | largely unknown; only bounded |
| a proof that Z_{n,m} ⊄ Ω_n at polynomial padding | equivalent to the mint above |
| positivity/vanishing of the relevant Kronecker coefficients in the rectangular regime | deciding Kronecker positivity is NP-hard in general (BIP §1(b) says so); rectangular open |
| the algorithm deciding LR nonvanishing / Noether normalisation at scale | domain 3; listed as program machinery, not yet a separation |

**UNREACHABLE (a verdict under a named reading)**

| piece | named reading |
|---|---|
| occurrence obstructions (zero vs positive multiplicity) for the padded permanent | the *occurrence* instrument; BIP Thm 1.4, n ≥ m²⁵ |
| asymptotic / moment-polytope methods on Kronecker or GCT coefficients | the *asymptotic* reading; ruled out (BIP §1(b), citing earlier work and Kumar's Alon–Tarsi-conditional result) |
| separating the two by a reading both rings share | Fig 2 :40, the shared-evidence-pool reading |

Note the asymmetry the list makes visible: the *form* (invariant + violator) is HELD, the *specific
violator* is OWED, and the *cheapest instrument* for finding it is UNREACHABLE. That is exactly
Fig 6 :27's "depth vs genuine absence look the same from inside."

---

## VERDICT

**From the figures.**

GCT supplies the *shape* of a hardness proof and one of its two halves. It is a MINT at the bond
level (multiplicity, the arrangement), aimed at a per-slot residual (per λ), inside a single frame's
closure. In the Tether's terms it is **not an IMPORT**: nothing in the multiplicity comparison adds
an atom to the world. Under Fig 6 :21 it can therefore reach a gap but cannot mint the atom that
certifies separation; the certifying witness is imported from outside the instrument or not at all
(Fig 9 :19, Fig 14 :152).

- The invariant-with-violator **form** is HELD and legal: a multiplicity function is an invariant,
  a λ with a gap is a violator, and the readings compose without bound (Fig 14 :147).
- The **violator at polynomial padding** is OWED. This is the named mint, and nothing opened
  supplies it.
- The **occurrence instrument** is UNREACHABLE, as a verdict under that named reading (BIP).
- The **multiplicity instrument** is not refuted and not proved: it is the bonded reading that Fig
  12 says carries the information occurrence discards. Whether a gap exists is a reachability
  question that cannot be self-certified (Fig 8 :39).

So, to the question as asked: **GCT can supply the invariant, and the violator only as a named
mint.** It is a MINT inside a closure, not an IMPORT; and its no-go results are partial
complementarity theorems, not a refutation of the program.

**Cost if wrong.** If the multiplicity route also fails, the program has spent its search budget
inside one instrument; Fig 6 :24 prices a wrong atom "above starting from primitives." But a failed
GCT pays back rather than vanishing: "A refutation adds a term that refuses; it removes nothing, and
the reach falls because something was added rather than because anything was deleted" (Fig 6 :42-43).
A no-go theorem is a term that refuses, and the record keeps it.

**Undoable.** Yes. The record only grows and reach is derived, so a wrong reading can be withdrawn
without deleting history (Fig 6 :42-46). This is why the no-go results are safe to bank.

**Reversed by.**
1. A proved multiplicity gap at polynomial padding for infinitely many m (the mint pays; the
   program's OWED becomes HELD).
2. A proved theorem that no multiplicity obstruction exists (the reach falls; the whole program
   becomes UNREACHABLE under the multiplicity reading).
3. A second, independent instrument (not Kronecker coefficients) that reads the same two rings and
   agrees (this would repair Fig 2 :40 and convert a convention into a candidate verdict).

Items 1 and 2 are the two horns of Fig 14 :151: "a composition holding two readings in one pass at
preserved cost would end the duality; its proven non-existence would complete it."

---

## SOURCES

Opened and read (quoted above):

1. Wikipedia, *Geometric complexity theory*, revision of 2026-11-24 (read 2026-12-14).
2. P. Bürgisser, C. Ikenmeyer, G. Panova, *No occurrence obstructions in geometric complexity
   theory*, J. Amer. Math. Soc. 32 (2019) 163–193; arXiv:1604.06431 (abstract and full HTML text of
   §1–2 read).
3. J. Dörfler, C. Ikenmeyer, G. Panova, *On geometric complexity theory: Multiplicity obstructions
   are stronger than occurrence obstructions*, ICALP 2019; arXiv:1901.04576 (abstract read).
4. Hexagon preprint hexagon:2612.00479v1, *Multiplicity gaps and degree bounds in Mulmuley and
   Sohoni's permanent–determinant program* (Dec 2026; abstract page read; AI-generated,
   human-unchecked, recorded as a pointer only).

Found in search but **not opened**, and therefore not cited as evidence: M. Bläser, *Introduction to
Geometric Complexity Theory* (Theory of Computing, 2025); Landsberg, *Geometry and Complexity
Theory* (Cambridge UP); Mulmuley–Sohoni, *GCT I* (SIAM J. Comput. 2001) and *GCT II* (SIAM J. Comput.
2008); Mulmuley, *On P vs. NP and geometric complexity theory* (J. ACM 2011); Efremenko, Landsberg,
Schenk, Weyman on shifted partial derivatives; the MathOverflow question *What are the current
breakthroughs of GCT?*.
