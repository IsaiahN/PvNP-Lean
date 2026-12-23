# Loop settlement_dial_32: subfunction-count measure jump exact (J forced 2^n-scale) + GCT n=3 values only in AI-generated unchecked source

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_31 `6b049046`, clean for our files.

DECIDES: (1) structural subfunction-count measure — jump,
cap, gap computations; (2) GCT n=3 multiplicity extraction
from opened sources. HOURS: kernel definitions/proofs (§38);
opened fetch (arXiv:1604.06431 body already fetched dial_31;
AI-generated Hexagon preprint abstract fetched this room,
provenance warning below); one build. PRIOR: dial_26/27
(width collapse, expanded width), dial_29 (measure cap n,
jump J), dial_30/31 (GCT occurrence closed; multiplicity
data missing).

## 1. SUBFUNCTION-COUNT MEASURE: jump 2^{|F|}−2 exact — measure route dead in structural form too

Measure (§38): `subMeasure σ F = 2^{|expandedLine σ F|}`
(subset-lines of the expansion = subformula candidates in
the Finset encoding). Kernel verdicts (DISCHARGED):
- `subMeasure_le`: μ ≤ 2^n always.
- `subMeasure_mp_mono`: μ(C) ≤ μ(A∪C) (pow monotone +
  dial_29 expanded_mp_mono).
- `subMeasure_extension_jump`: ∀F ∃σ, μ_σ({0}) = 2^{|F|}
  (σ constant F; singleton biUnion = F). Written measure of
  {0} is 2^1=2 (itself, identity substitution): jump =
  **2^{|F|} − 2**, arbitrary up to 2^n−2 at |F|=n.
Gap computation: measure-gap size bound = gap/J with
J ≥ 2^{|F|}−2 forced by the example (any jump-bound field
`MeasureLBHyp.jump_bound` (§35) valid for all derivations
needs J ≥ 2^n−2 in the worst case). Counting principles:
PHP target line = full grid var set, μ = 2^{Θ(n²)} capped
at 2^{vars}... in Fin n encoding with n = #vars: μ(target)
≤ 2^n (cap), μ(axiom clauses) = 2^{clause width}: gap
≤ 2^n, J up to 2^n ⇒ bound ≤1 trivial. Even the *best case*
J (bounded by axiom/target structure) cannot beat the cap:
μ ≤ 2^n always (proved), so gap/J ≤ 2^n/J and J=2^{Θ(n)}
at extension steps of size Θ(n) — superpoly gap impossible:
**structural subfunction measure dead for superpoly**, exact
terms: cap 2^n, jump 2^{|F|}−2. (Variant (b) union over
subformulas' restriction counts inherits the same jump:
extension line's subformulas = subformulas of F expanded —
jump counted above is for the single-line measure; unions
only enlarge it.) Dial_30's expanded-cardinality measure
(cap n, jump ≤n) and this subfunction measure (cap 2^n,
jump ≤2^n) fail at opposite ends: no measure in this family
has small cap + small jump + large gap simultaneously —
that triple is exactly the Krajíček measure desideratum
and both candidates miss it by the dial_26 extension example.

## 2. GCT n=3 MULTIPLICITY EXTRACTION: values exist only in AI-generated unchecked source (provenance-flagged)

Fetch outcome this room: Hexagon preprint hexagon:2612.00479v1
"Multiplicity gaps and degree bounds in Mulmuley and Sohoni's
permanent-determinant program" FETCHED (abstract + provenance
statement). Verbatim relevant claims: "Without padding we
construct explicit gaps in every size at least three";
"Theorem 1.3, the cubic example of Landsberg, Manivel and
Ressayre, six against five"; "The separation in equal size
is known (Mignon-Ressayre; Landsberg-Manivel-Ressayre). No
separation of complexity classes." Provenance (fetched
verbatim): "Primarily AI-generated text... The mathematics
and text were AI-produced and checked by separate instances
of GPT-6 Astra...; no human has checked it; nothing is
formalized here." Grade: **UNVERIFIED** — the 6-vs-5 pair is
taken as a named-field statement only (§38
`MissingLemma_GCTMultiplicityValuesHyp.values_at_n3`:
∃λ, multDet λ = 5 ∧ multPerm λ = 6), not as established
data. Peer-reviewed opened content remains dial_31's:
Bürgisser–Ikenmeyer–Panova Thm 1.4 (occurrence impossible,
n≥m²⁵), Props 2.3/2.4 occurrence constructions, K_n≤k_n
definitions, dc(per_n) Ω(n²) best-known LB, Ω₃ boundary
determined (Hüttenhain–Lairez, dial_31 record) with no
multiplicity value pairs in fetched text. Verdict:
**gap_exists at n=3: claimed (6 vs 5) only at unverified
grade; verified-grade data insufficient — field stands,
no values asserted.** Padding bounds from the same source
(Thm 1.5 trace bound: padded gap needs md>n and m²λ₂>n)
recorded as unverified-grade context only.

## DOPPLER

Cluster: structural-measure/GCT terms. N_before 2
(subfunction jump budget; n=3 multiplicity values);
N_after 2 (jump 2^{|F|}−2 kernel term; unverified 6-vs-5
pair) — contents sharpened; net 0; zoom +1 (jump budget
level); error_named yes (extension jump exact; AI-provenance
warning verbatim). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §38 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (166 incl. four new §38 prints)
  subsets of trio or none (`gctMultiplicityValues_conditional`
  propext only); `sorryAx` none; source grep `sorry|admit`
  no hits (pre-commit check).
- HEAD at start `6b049046` (dial_31); finish-check tip dial_31
  (no sister commits during loop at check time); our files only.
- Opened sources FETCHED this room: Hexagon 2612.00479v1
  abstract+provenance (AI-generated, unchecked — graded
  UNVERIFIED in text). arXiv:1604.06431 body was fetched in
  dial_31 (Thm 1.4/Props quoted there carried).
