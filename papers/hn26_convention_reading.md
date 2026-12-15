# HN26 convention reading - does the hypothesis `h` get the oracle in `GapLearn^O`?

Read-only. One definitional question, one answer. No P=NP or P!=NP claim is made.

Paper: S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland",
ECCC TR26-052 rev.1 (23 June 2026); STOC 2026, DOI 10.1145/3798129.3800755.

## WHAT WAS OPENED

- `https://eccc.weizmann.ac.il/report/2026/052/` - the ECCC report page (HTML), rev.1 record.
- `https://eccc.weizmann.ac.il/report/2026/052/revision/1/download` - attempted; the
  fetcher returned `Unsupported fetched file content type: application/pdf`, so the PDF
  itself was not readable through that tool.
- `C:\Users\Admin\Desktop\decode\banks\tr26052_fetched\TR26-052_rev1_FETCHED_2026-12-11.txt`
  - the fetched ECCC rev.1 text (PDF text extraction), read for the definitions,
  Section 1.3, Section 7, and the parts of Sections 3, 5 and 6 cited below. The matching
  PDF sits beside it in the same folder. The extraction has PDF artifacts (subscripts on
  their own lines, words run together); quotes below join broken lines and say so.
- `PvNP-Lean/papers/loop_wee_oracle.md` - the Wee-oracle room this reading serves.
- Ren & Santhanam, "A Relativization Perspective on Meta-Complexity", STACS 2022,
  LIPIcs 219, 54:1-54:13 - the DROPS/author text, for the standard relativization
  convention (quoted in the last section).
- Allender, "The New Complexity Landscape around Circuit Minimization" - the survey
  text, for `MCSP^A` with oracle gates.

## THE VERBATIM DEFINITION

Definition 1.2, from the rev.1 text (lines 152-171). The extraction splits
`Gap^{ε,γ}_{σ}Learn[ℓ]` and the probability subscripts across lines; the words are exact.

> Definition 1.2 (GapLearn). For σ,ℓ ∈ N and ε,γ ∈ [0,1], the problem Gapε,γLearn[ℓ] is defined as
> σ
> follows. Given parameters 1n and 1s and access to an example oracle E, where the oracle E returns
> random and independent samples drawn from a distribution over {0,1}n ×{0,1} that is promised
> to be samplable with advice complexity ℓ, distinguish the following two cases:
> (Yes Cases) There exists a linear-time program h of length s such that
> Pr [h(x) = b] ≥ 1−ε.
> (x,b)∼E
> (No Cases) For all programs h of length at most σ·s,
> 1 γ
> Pr [h(x) = b] ≤ + .
> (x,b)∼E 2 2

Cleaned rendering of the same lines (reconstruction, not a new quote):
`Gap^{ε,γ}_{σ}Learn[ℓ]`: given `1^n`, `1^s` and access to an example oracle `E`
returning samples from a distribution samplable with advice complexity `ℓ`:
Yes: exists a linear-time program `h` of length `s` with `Pr_{(x,b)~E}[h(x)=b] ≥ 1−ε`;
No: for all programs `h` of length at most `σ·s`, `Pr_{(x,b)~E}[h(x)=b] ≤ 1/2 + γ/2`.

The notation for `h` is exactly "program h" (Yes case: "linear-time program h of length s";
No case: "programs h of length at most σ·s"). Nothing in Definition 1.2 attaches an oracle
to `h`; the only oracle named there is the example oracle `E`.

## ADJACENT LINES ON ORACLE ACCESS

- On the Valiant formulation (lines 149-151): "where a learner is given oracle access to
  an example oracle E, which returns a labeled example (x,h(x)) for an unknown function h,
  and is asked to compute a function that approximates h."
- On what the hardness theorem gives the learner (lines 1952-1954): "Note that the
  Theorem 1.3 states the result in a setting where only access to samples is provided
  (as defined in Definition 1.2). The proof above also works in the stronger setting where
  the learner is given the description of the underlying distribution for learning."
- On relativization (Section 1.3, lines 389-394): "The first barrier is the relativization
  barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus
  non-relativizing proofs are necessary for ruling out Pessiland. In fact, Theorem 1.3
  is non-relativizing (see [Ko91; Hir22]). Thus, it may be possible that the inapproxima-
  bility factor σ(ℓ) = O(ℓ) of Theorem 1.5 can be improved to σ(ℓ) = ℓ1−o(1) by relativizing
  proofs, which is sufficient for ruling out Pessiland. Whether there is a relativizing
  barrier for improving Theorem 1.5 or not is left as an important open question."
- On oracles (Section 7, lines 3373-3375): "Can we explain the difficulty of matching the
  inapproximability factors in Corollary 1.4 and Theorem 1.5? For example, is there an
  oracle under which the factor in Theorem 1.5 cannot be improved further?"
- In the proof of the reduction, `h` is written as an oracle machine: line 2456,
  "Pr hO(-,z;ρ)(S,x,z) = b" (an `h` with the inverter as oracle). So "program" is a
  machine model that can be given oracle access when a construction needs it; the
  definition itself does not fix whether it has it.

## FINDING: THE PAPER IS SILENT

The paper never states whether the `h` quantified in `GapLearn^O` is a plain program or
an oracle program. Definition 1.2 names only the example oracle `E`; Section 1.3 and
Section 7 discuss relativization and an oracle for the factor question without fixing
the hypothesis convention. This is not an inference from absence of a quote - the
searched text has no clause about `h`'s oracle access.

## THE TWO CONVENTIONS AND THEIR CONSEQUENCES AT WEE'S ORACLE

Let `O = (V^π, V_f, T, PSPACE)` be Wee's oracle (Wee, TCC 2006, Construction 2:
"In addition, we provide access to a PSPACE oracle.").

1. Plain-program convention (`h` has no `O`): the No-case search
   "does there exist `h` of length `≤ sσ1` with high agreement?" is an unrelativized NP
   statement over plain programs. `O` contains a PSPACE oracle, so `PSPACE ⊆ P^O`, and
   the deciding machine is in `BPP^O ⊆ HeurBPP^O`. Verdict: **EASY at σ1** relative to
   `O`. (The room's derivation, `loop_wee_oracle.md` VERDICT 2; it is an inference from
   `GapLearn ∈ MA ⊆ PSPACE` and Wee's PSPACE component, not a statement in HN26.)
   In this reading Corollary 1.6 does not hold at `O`, since Pessiland holds there
   (Wee) while the hard-at-`σ1` conjunct fails.

2. Oracle-program convention (`h^O`, `h` is an oracle machine with access to `O`): the
   same search is an `NP^O` statement. Relative to `O`, `NP^O ⊄ P^O` (the room's
   inference from Wee's hard-on-average language in `NP^O` and `P^O ⊆ P/poly^O`), so the
   PSPACE oracle does not answer it and the easiness derivation does not go through.
   Verdict: **OWED / open** - no hardness at `σ1` is established, and no easiness is
   established either.

Neither reading shows `GapLearn` hard at `σ1` relative to `O`; in neither reading does
Wee's oracle witness a `σ1` relativizing barrier by itself.

## WHICH CONVENTION IS THE STANDARD READING OF `GapLearn^O`

**Decided: the oracle-program convention (`h^O`) is the standard/faithful reading.**
It is a convention, not a theorem, and HN26 do not state it.

Reasons, with sources:

- Relativized meta-complexity gives the oracle to the hypothesis class. Ren & Santhanam
  (STACS 2022) define: "MCSP^O[x,s] = 1 if and only if in the oracle world with oracle O,
  the circuit complexity of the truth table x is at most s" - i.e. `MCSP^O` is the
  minimum size of a circuit with `O`-oracle gates, not a plain circuit. Allender's survey
  states it directly: "We can define MCSP^A to be MCSP for oracle circuits with
  A-oracle gates. That is, MCSP^A = {(f, i) : f has an A-oracle circuit of size at most i}."
- Relativized Kolmogorov complexity is defined with an oracle universal machine,
  `K^A(x) = min{|p| : U^A(p) = x}`; a "program" in the relativized world is an oracle
  program. `GapLearn` is the minimum description length of programs, so its hypothesis
  class is exactly this kind of program class.
- Ren & Santhanam also note that in a relativized world every machine has the oracle:
  "in the relativized world with A oracle, a Turing reduction has access to not only
  MCSP^A but also A itself." Uniform relativization is the norm; singling out the
  hypothesis class to remain oracle-free is a hybrid, not the standard relativization.
- HN26's own proof writes `h` as an oracle machine (`h^{O(-,z;ρ)}`, line 2456), showing
  the "program" model is not inherently oracle-free; oracle access is a parameter of
  the surrounding construction.

Caveat: the literal text of Definition 1.2 mentions only `E` as an oracle, so a reader
who relativizes only the deciding machine gets the plain convention. That is a defensible
literal reading of the page, but it is not the standard meaning of the superscript in
`GapLearn^O`.

## CONSEQUENCE FOR THE WEE-ORACLE ROOM

The room's split stands, but its weights change. Under the standard (`h^O`) reading the
honest verdict at Wee's oracle is **OWED**, not EASY: the EASY verdict is a theorem only
under the plain-program convention, which is the non-standard hybrid. The definitional
clause remains the smallest live piece, and the paper does not settle it.
