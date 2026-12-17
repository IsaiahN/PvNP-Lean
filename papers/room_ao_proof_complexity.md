# ROOM AO — propositional proof complexity as the collapse+bridge substrate (algebraic systems)

```
DECIDES:     assess whether propositional proof complexity - specifically its algebraic
             systems Nullstellensatz (degree/sparsity), Polynomial Calculus (proof degree),
             IPS (circuit measure) - satisfies the collapse+bridge conjunction: bridge =
             Cook-Reckhow (NP=coNP iff a polynomially bounded propositional proof system;
             NP!=coNP => P!=NP), collapse = degree/measure handles with real lower bounds.
             Decide per system: does its collapse handle survive the bridge to the Boolean
             class, or does the universal-over-all-systems gap remain? If a handle survives ->
             name it as a candidate for the atom; if not -> close as
             COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY, forall-systems gap open, atom OWED.
             A = B -> do not run it.
HOURS:       one document pass; web reads marked NOT SEARCHED on failure.
PRIOR CASE:  the 2016 Algebraic Proof Complexity survey [Cook-Reckhow Thm 2.1; lower bounds
             for every pps separate NP/coNP]; Miksa-Nordstrom [PC degree via expander
             clustering]; Grochow-Pitassi IPS [superpoly IPS => VP!=VNP]; the 2026 JACM
             'Towards P!=NP from Extended Frege lower bounds' [self-provability; feasible
             witnessing; conditional bridge]; Room AM [collapse+gap minimum set];
             Run 1560 [why arithmetic verdict reachable].
ANALOGUE:    a proof system is a computation whose cost is proof size [actors / currency /
             anchor = prover-refuter / proof size and degree / the tautology family].
LIMIT:       Cook-Reckhow's forall is over ALL proof systems - lower bounds for restricted
             systems are progress, not the verdict; no circuit lower banked; the
             self-provability bridge is conditional on its tautology premise; two grades
             never merged; NOT FOUND never ABSENT.
```

Scope: NO P=NP OR P!=NP CLAIM; NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED; no lower bound against any circuit class; two grades (formal/protocol) never merged; the four systems are never merged; NOT FOUND is never ABSENT; the kernel is the arbiter.

Lineage: this room runs on the Room AM six-enabler finding (Run 1560) — arithmetic had a size⇒measurable-invariant handle (degree + shifted-partial-derivative span) that discharged a ∀ by a finite comparison; Boolean has no such handle. The question here is whether any propositional proof system supplies one.

---

## 1. QUESTION

Does propositional proof complexity satisfy the collapse+bridge conjunction? Concretely: collapse = a degree/measure handle with a real (unconditional, system-level) lower bound; bridge = Cook-Reckhow, which transfers proof-size lower bounds to a Boolean class separation. Per system (Nullstellensatz, Polynomial Calculus, IPS, Extended Frege), decide whether the collapse handle survives the bridge to the Boolean class (an unconditional route from a lower bound in that system to NP ∉ P/poly), or whether the ∀-over-all-proof-systems gap remains. Hold the 2016 survey's ∀-clause and the 2026 paper's "unclear if a concrete system suffices" side by side; do not resolve by majority.

---

## 2. DOMAIN CENSUS (per system, never averaged — Fig 1 :19/:22)

Partition, not union: each system has its own actors/currency/anchor and its own collapse handle. Averaging them into "proof complexity proves lower bounds" is exactly the Fig 1 :22 error.

| Object | Actors | Currency | Anchor | Collapse handle |
|---|---|---|---|---|
| **Cook-Reckhow bridge** | prover–refuter / poly-time verifier | proof **size**, paid in validity (TAUT is the range) | the tautology family / TAUT | none — this is the transfer, not a bound |
| **Nullstellensatz (NS)** | prover–refuter / polynomial system | degree and sparsity of the certificate | an unsolvable system of polynomial equations over a field | certificate degree/sparsity ⇒ lower bound at the NS level |
| **Polynomial Calculus (PC/PCR)** | prover–refuter / the ideal | proof **degree** (⇒ size, Impagliazzo et al.) | an unsatisfiable CNF over expander graphs (FPHP/Tseitin encoding) | degree ⇒ exponential size |
| **IPS** | prover–refuter / algebraic circuit | algebraic **circuit size** of the certificate | a tautology family, via a VNP certificate | certificate circuit size ⇒ VNP≠VP |
| **Extended Frege (EF)** | prover–refuter / bounded arithmetic S¹₂ | proof length + self-provability / feasible-witnessing axioms | the witnessing formulas w^k_n(f) and SAT | conditional: lower bound + tautology premise ⇒ SAT∉Circuit[n^{εk}] |

Strain check: the Cook-Reckhow row's currency is *validity* (Run 1515), not frame independence; each system row's currency is a *measure* (degree, size, circuit size). They are different quantities — do not let the EF row's circuit-size conclusion be read as if it were a Cook-Reckhow proof-size measure.

---

## 3. TETHER (verbatim BEFORE concluding)

Quoted from `watson/FIGURES_TEXT.md` before any verdict below.

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → the four systems' degree/measure handles are mints within the proof-complexity closure; composing them cannot add the Cook-Reckhow ∀-discharging atom.
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → a collapse handle inside a restricted system cannot cross to the Boolean class without an import; the ∀-gap is a wall, not a missing effort.
- **Fig 1 :27** — "They are frame-internal. A frame cannot score itself with a quantity it also produces." → degree/circuit-size measures are non-producing measurements of the *proof*, which is why they are genuine handles; the Cook-Reckhow bridge's validity currency is the one that transfers.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → no unconditional superpoly IPS/EF lower bound found is NOT FOUND, never ABSENT; the Boolean failure is a horizon report, not a verdict of impossibility.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → a restricted-system lower bound is a filter (it prices the budget of one system); only a ∀-discharging argument would be the witness. The 2026 paper's feasible witnessing is an attempted witness but carries a tautology premise.
- **Fig 2 :40-41** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" / "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" → the survey's ∀-clause and the 2026 paper's ∀-clause are one evidence pool (both restate Cook-Reckhow), so their agreement corroborates the convention, it is not two witnesses.
- **Fig 12 :117** — "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." → NS/PC/IPS/EF share the proof-size atom but differ in the handle bond; the algebraic VP/VNP bond (IPS) and the conditional EF bond are different substances, never to be merged into one "proof lower bound."

**Strain tests.** Fig 6 :21/:23 govern closure-crossing, applied only to the bridge step; they do not deny the reality of system-level lower bounds (which are mints inside the closure). Fig 1 :27 governs measurement-vs-production, applied to degree/circuit-size measures; it is not used to decide the Cook-Reckhow equivalence. Fig 8 :39 governs absence claims, applied only to NOT-FOUND lower bounds; it does not say the Boolean verdict is impossible. Fig 9 :60 was considered for "system lower bound as witness" and REFUSED — a restricted-system lower bound filters the budget, it does not discharge the Cook-Reckhow ∀. Fig 2 :40-41 governs corroboration, so the two ∀-statements are one pool, not two independent checks.

**Triangulation (one witness, not two).** Fig 6 :23 + Fig 9 :60 + Fig 12 :117 agree: a handle that stays inside one system's closure cannot hand a verdict to the Boolean class; only the ∀-discharging witness can, and none of the four systems supplies one unconditionally. World corroborates (below); agreement is one evidence pool (Fig 2 :40-41).

---

## 4. WORLD — each source opened at source, quoted with author/venue/year, and the per-system verdict it licenses

### 4.1 The 2016 survey — BRIDGE verification
**Source opened:** ECCC TR16-101 (1 July 2016) and the ACM SIGLOG News 3(3), 2016 version. Toniann Pitassi and Iddo Tzameret, *"Algebraic Proof Complexity: Progress, Frontiers and Challenges."* Page/venue: ECCC TR16-101; ACM SIGLOG News, Vol. 3, No. 3, pp. 21–43, 8 August 2016.

Verbatim passages:
> "The seminal work of Cook and Reckhow [Cook and Reckhow, 1979] showed that in its strongest form, proof-size lower bound questions relate directly to fundamental hardness questions in computational complexity: establishing super-polynomial lower bounds for *every* propositional proof system would separate NP from coNP (and thus also P from NP)."

> "Theorem 2.1 (Cook-Reckhow [Cook and Reckhow, 1979]). NP=coNP *if and only if there is a polynomially bounded propositional proof system.*"

> "Therefore, proving lower bounds against stronger and stronger propositional proof systems is clearly a formidable problem, as it can be considered as partial progress towards proving NP≠coNP (and thus P≠NP). … Though proving lower bounds on (Extended) Frege proof sizes for some families of tautologies would not amount to NP≠coNP, it would still constitute a breakthrough in complexity theory."

**Bridge half — VERIFIED as a transfer bridge.** Cook-Reckhow defines a proof system as a poly-time onto function whose range is TAUT: the currency is *validity* (every tautology has a checkable proof), exactly Run 1515's "validity is a bridge's only currency." The equivalence is a theorem transferring proof-size to the Boolean class relation NP vs coNP; NP≠coNP ⇒ P≠NP is the contrapositive of P=NP ⇒ NP=coNP. So the bridge itself is sound and reaches the Boolean class. **What does not cross is a single system's lower bound**: the bridge's input is a ∀ over *every* pps. This room asserts no side of the equivalence. Honest scope note: Cook-Reckhow yields NP≠coNP (hence P≠NP), not directly NP∉P/poly; the stronger circuit separation is what the 2026 paper targets, conditionally (§4.4).

**Per-system verdict from this source:** for NS, PC and EF, lower bounds are "partial progress," explicitly "would not amount to NP≠coNP" — COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY. For IPS, the same survey states the algebraic bridge (§4.3).

### 4.2 Mikša and Nordström, CCC 2015 — PC
**Source opened:** CCC 2015 (LIPIcs Vol. 33, pp. 467–487) and ECCC TR15-078. Mladen Mikša and Jakob Nordström, *"A Generalized Method for Proving Polynomial Calculus Degree Lower Bounds"*, 30th Conference on Computational Complexity (CCC 2015), Schloss Dagstuhl, 6 June 2015.

Verbatim (abstract):
> "We study the problem of obtaining lower bounds for polynomial calculus (PC) and polynomial calculus resolution (PCR) on proof degree, and hence by [Impagliazzo et al. '99] also on proof size. [Alekhnovich and Razborov '03] established that if the clause-variable incidence graph of a CNF formula F is a good enough expander, then proving that F is unsatisfiable requires high PC/PCR degree. We further develop the techniques in [AR03] to show that if one can 'cluster' clauses and variables in a way that 'respects the structure' of the formula in a certain sense, then it is sufficient that the incidence graph of this clustered version is an expander. As a corollary of this, we prove that the functional pigeonhole principle (FPHP) formulas require high PC/PCR degree when restricted to constant-degree expander graphs. This answers an open question in [Razborov '02], and also implies that the standard CNF encoding of the FPHP formulas require exponential proof size in polynomial calculus resolution."

Verbatim (Theorem 2.2, the degree⇒size collapse):
> "Let F be an unsatisfiable CNF formula of width W(F) over n variables. Then S_PCR(F⊢⊥) = exp(Ω((Deg(F⊢⊥) − W(F))²/n))."

Scope correction, stated honestly: the paper's explicit hard family is the **functional** pigeonhole principle (FPHP) over constant-degree expanders, not a general PHP claim; Tseitin enters the paper only as a case where such clustering is "already implicit" in resolution lower bounds (not as this paper's new PC result). No "all PHP/Tseitin Ω(n)" overclaim is made. The degree⇒size relation is credited to Impagliazzo et al. '99, not to this paper.

**Verdict from this source:** a genuine collapse handle (expander clustering ⇒ linear degree ⇒ exponential size), real at the PC level. It is a lower bound for PC only; the survey's ∀-clause still applies. COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY.

### 4.3 Grochow and Pitassi — IPS
**Sources opened:** JACM 65(6), Article 37, December 2018 (DOI 10.1145/3230742); ECCC TR14-052 (14 April 2014); FOCS 2014; and the survey's Theorem 3.1 (ECCC TR16-101). Joshua A. Grochow and Toniann Pitassi, *"Circuit Complexity, Proof Complexity, and Polynomial Identity Testing: The Ideal Proof System."*

Verbatim:
> "We introduce a new and natural algebraic proof system, whose complexity measure is essentially the algebraic circuit size of Nullstellensatz certificates. … we show that any super-polynomial lower bound on any Boolean tautology in our proof system implies that the permanent does not have polynomial-size algebraic circuits (VNP ≠ VP). … Note that there was no proof system prior to ours for which lower bounds on an arbitrary tautology implied *any* complexity class lower bound."

> "Theorem 1.2 (Brief; see Section 4 for the Full Statement). Super-polynomial lower bounds for the Ideal Proof System imply that the permanent does not have polynomial-size algebraic circuits, that is, VNP ≠ VP."

> "Theorem 1.2. A super-polynomial lower bound on [constant-free] Hilbert-like VP-IPS_R proofs of any family of tautologies implies VNP_R ≠ VP_R [respectively, VNP₀_R ≠ VP₀_R], for any ring R."

Survey's restatement:
> "Theorem 3.1 (Grochow-Pitassi [Grochow and Pitassi, 2014]). For any ring R, a super-polynomial lower bound on IPS proofs over R of any family of tautologies implies VNP_R ≠ VP_R."

**Verdict from this source:** IPS has the strongest collapse handle in the room — the certificate circuit-size measure transfers a system lower bound into a *complexity-class* separation. But the destination is **VP vs VNP (algebraic)**, not the Boolean class; VP≠VNP is not stated in any opened source to imply NP≠coNP or NP∉P/poly. Moreover, no *unconditional* superpoly IPS lower bound is banked here: the opened conditional material (ECCC TR19-142, Alekseev–Grigoriev–Hirsch–Tzameret, revision 28 Dec 2022) makes IPS lower bounds depend on the Shub–Smale hypothesis, and ECCC TR25-080 (Elbaz–Govindasamy–Lu–Tzameret, 20 June 2025) obtains lower bounds only for *fragments* of IPS. IPS is therefore a genuine different-closure bridge (Room AM's algebraic mechanism), nameable as a candidate for an **algebraic** atom, NOT for the Boolean audit atom. NOT FOUND never ABSENT (Fig 8 :39).

### 4.4 Pich and Santhanam, 2023/199 → JACM 2026 — Extended Frege
**Sources opened:** ECCC TR23-199 (9 December 2023); arXiv:2312.08163 (13 December 2023); JACM 73(2), Article 12, pp. 1–27, published 23 April 2026 (DOI 10.1145/3801091). Ján Pich and Rahul Santhanam, *"Towards P≠NP from Extended Frege lower bounds."*

Verbatim (the ∀-clause — held alongside the survey):
> "One issue with this program is that it is unclear if there is a *concrete* proof system such that lower bounds for that system would imply P≠NP, as the separation is only known to follow if we have lower bounds for *every* proof system, including very powerful proof systems that are not studied in practice. In contrast, the circuit complexity approach to the P versus NP problem only requires super-polynomial lower bounds for a concrete circuit model, namely general Boolean circuits."

Verbatim (the conditional bridge):
> "We show that if the witnessing formulas are tautologies, then any super-polynomial lower bound for Extended Frege augmented with w^k_n(f) axioms implies that SAT requires super-polynomial size Boolean circuits."

Verbatim (Theorem 1, part 1, the precise gate):
> "Suppose that there is a p-time function f such that for each big enough n, w^k_n(f) is a tautology. If EF + w^k(f) is not p-bounded, then SAT_n ∉ Circuit[n^{εk}] for infinitely many n."

Verbatim (the framework):
> "Our approach is based on the new concept of *self-provability* of Boolean formulas, and on the use of *feasible witnessing of lower bounds* to establish self-provability."

Verbatim (the trivial/concrete distinction):
> "It is essentially a trivial observation that there is some proof system P such that if P is not p-bounded then NP≠coNP. … It would be dramatically different to obtain such a connection for a concrete proof system."

**Verdict from this source:** EF is the only system in the room whose bridge aims directly at the Boolean circuit class, but the bridge is **conditional on a tautology premise** (w^k_n(f) tautological) and, in the S¹₂ form, on provability in bounded arithmetic of a circuit lower bound / OWF-learning reduction — i.e. its premise already costs a circuit lower bound (the route ceiling, Room AM's LIMIT). The authors themselves say it is unclear whether a concrete system suffices and that the ∀ remains. So EF supplies the most premise-aimed *gate*, not a surviving unconditional handle. COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY; forall gap open; atom OWED. No separation is claimed or banked.

---

## 5. VERDICT PER SYSTEM (with reversers), held separate

### 5.1 Nullstellensatz — COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY
Real collapse handle: certificate degree/sparsity, a non-producing linear-algebraic measurement (Fig 1 :27). Unconditional system-level lower bounds are classical in the literature; none transfers. NS is p-simulated by stronger systems, so an NS lower bound is absorbed before the Cook-Reckhow ∀ can be met. **Reversers:** (i) an unconditional theorem that an NS lower bound on some family forces NP≠coNP; (ii) a proof that NS p-simulates every Cook-Reckhow system (contradicted by the existence of IPS/EF simulations in the opened sources). Neither observed. Atom OWED.

### 5.2 Polynomial Calculus — COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY
Real collapse handle: expander-clustering ⇒ linear proof degree ⇒ exponential size (Mikša–Nordström, CCC 2015; degree⇒size via Impagliazzo et al. '99). This is a genuine finite measurement discharging a ∀ *inside PC*, but the ∀ it discharges is over PC proofs, not over circuits. PC is p-simulated by IPS/EF, so the handle is absorbed; the Cook-Reckhow ∀ over *all* systems is untouched. **Reversers:** (i) a PC lower bound uplifted to a system that p-simulates all pps; (ii) withdrawal of the survey's ∀-clause. Neither observed. Atom OWED.

### 5.3 IPS — COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY for the Boolean class; algebraic bridge genuine but no lower bound banked
Real collapse handle: certificate circuit size, transferring an IPS lower bound to VP≠VNP (Grochow–Pitassi, JACM 2018). This is the one handle that reaches a complexity-class verdict — but into the **algebraic** class, reproducing Room AM's arithmetic reachability, not the Boolean class. No unconditional superpoly IPS lower bound is held (conditional fragments only). **Reversers:** (i) a proved implication VP≠VNP ⇒ NP∉P/poly (not in any opened source; would be a new import with source gate + shadow test); (ii) an unconditional superpoly IPS lower bound (NOT FOUND, never ABSENT). Neither observed. Named as a candidate for the **algebraic** atom only; the Boolean audit atom stays OWED.

### 5.4 Extended Frege — COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY; conditional gate named, not fired
No unconditional EF lower bound; the Cook-Reckhow ∀ is explicitly unresolved by the authors (Pich–Santhanam, ECCC 2023/199 / JACM 2026). The conditional bridge (EF+w^k(f) not p-bounded AND w^k_n(f) tautological ⇒ SAT∉Circuit[n^{εk}]) is the strongest named gate in the room, but its premise is either a tautology claim about a concrete f or S¹₂-provability of a circuit lower bound — both at or beyond the route ceiling. **Reversers:** (i) w^k_n(f) proved tautological unconditionally for a concrete f; (ii) S¹₂ proving the needed circuit lower bound (itself a circuit lower bound — not attempted here); (iii) removal of the ∀ by a concrete-system theorem. None observed. Atom OWED.

### 5.5 Conjunction verdict
The collapse+bridge conjunction **fails for all four systems** at the Boolean grade. The bridge is sound (validity currency, Run 1515); every collapse handle is a filter inside its own system's closure (Fig 9 :60). The ∀-over-all-proof-systems gap remains open. Close as **COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY, forall-systems gap open, atom OWED** — with IPS's algebraic bridge and EF's conditional Boolean bridge preserved as named, ungated handles (different substances, Fig 12 :117), never merged into a Boolean lower bound.

---

## 6. BETWEEN-LOOP AUDIT (six questions)

1. **Start → residual.** Start: "does propositional proof complexity satisfy collapse+bridge?" Residual: bridge verified, collapse real in each system, conjunction fails at the Boolean grade; the shape of the hole is the ∀ over systems.
2. **Traction.** Six figure lines quoted before concluding; four sources opened at source with verbatim quotes and author/venue/year; per-system handles and Boolean failures unbundled; Cook-Reckhow Thm 2.1 and the 2026 ∀-clause kept side by side (one evidence pool).
3. **Open.** The audit atom (a concrete-system handle that discharges the ∀), R3; IPS's missing unconditional lower bound; EF's tautology premise.
4. **Aggregate (unbundled).** NS degree/sparsity; PC expander clustering + degree⇒size; IPS certificate circuit size + VP≠VNP; EF self-provability + feasible witnessing + conditional SAT circuit bound; Cook-Reckhow validity bridge; survey ∀; 2026 ∀; conditional fragments (TR19-142, TR25-080) — each read per object, never "proof complexity proves lower bounds."
5. **Statuses.** Must-remain-true (with reversers): Cook-Reckhow equivalence; survey ∀-clause; Mikša–Nordström degree⇒size; Grochow–Pitassi Thm 1.2; Pich–Santhanam conditional theorem. Possibly true: a concrete-system ∀-discharging handle. Excluded here: P=NP / P≠NP claims, any circuit lower bound attempted or banked, merging the four systems, ABSENCE claims.
6. **Rooms.** None newly opened by this pass (A = B would be repetition): the Boolean atom remains import-gated (Fig 6 :23), the algebraic IPS atom is Room-AM-adjacent, the EF gate is a named conditional premise. Next piece below.

---

## 7. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure:** avoided — the ∀-gap is named as Cook-Reckhow's universal quantifier, not relabeled "e.g. stronger systems suffice."
2. **Anchor read too narrowly:** avoided — Cook-Reckhow's validity currency is read at full breadth (TAUT, NP vs coNP, P vs NP, and the stronger NP∉P/poly target kept distinct).
3. **Inert vocabulary:** avoided — "collapse," "bridge," "handle," "witness" each carry a typed bond (Fig 12 :117) and a source quote, not decorative use.
4. **Descriptive pricing:** avoided — per-system verdicts are gates with named reversers, not a price tag on an unpacked notion.
5. **Repetition as traction:** avoided — the four systems are distinct objects; no prior room is re-run (Room AM is cited as lineage only). Additionally, NOT FOUND → ABSENT was refused throughout (Fig 8 :39): missing lower bounds are horizon reports, not absences.

---

## 8. NEXT PIECE

The import (Fig 6 :23): a concrete-system handle that discharges the Cook-Reckhow ∀ without a tautology premise or a circuit-lower-bound presupposition — equivalently, the audit atom (a size⇒measurable-invariant handle with an exhibited violator and a non-producing verifier). The two named, ungated candidates to price first are IPS's algebraic bridge (what would make VP≠VNP imply a Boolean separation, with source gate + shadow test) and EF's conditional gate (what would make w^k_n(f) tautological for a concrete f without assuming a circuit lower bound). Toy-scale receipts alone would be repetition (A = B). None is built or banked here.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED. COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY; FORALL-SYSTEMS GAP OPEN; ATOM OWED. THE KERNEL IS THE ARBITER.
