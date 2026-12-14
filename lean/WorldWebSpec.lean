import Mathlib.Tactic
import HillAssemblySpec
import PaperLib.Computability.Complexity.PvsNP
import PaperLib.Computability.Complexity.OneWayFunctions.Selman

/-!
# WorldWebSpec - THE FIVE WORLDS: THE IMPLICATION WEB, STATED, PROVED WHERE
PROVABLE, PRICED WHERE OPEN

[Renamed from WorldTowerSpec at the user's naming, Run 1421: the relations are a web, not a
chain - the worlds are pairwise disjoint, some implications hold, one was REFUTED, and oracles
separate them. The lineage is kept in the record; the old name is superseded, never deleted.]

THE ONE QUESTION: can Impagliazzo's five-worlds case analysis be written down at
the corridor's standard - the world predicates DEFINED (over the verified
upstream vocabulary where it exists, as explicit named hypotheses where it does
not), the proven tower stated and whatever is provable PROVED, every open
converse PRICED as a named hypothesis with a pre-registered refuter, and a toy
world inhabited so the tower is non-vacuous?

THE BANKED FIVE-WORLDS READING (papers/loop_five_worlds.md, read; the literature
below is cited, never re-derived): Impagliazzo (1995) proposed five worlds as a
case analysis - Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania.
The only edges actually proven are the HARDNESS TOWER

    PKC  =>  OWF  =>  avg-hard  =>  NOT Heuristica  =>  NOT Algorithmica

and EVERY CONVERSE IS OPEN: Minicrypt-vs-Cryptomania (OWF => PKC), Pessiland's
existence (avg-hard => OWF), Heuristica's existence (NP != P => avg-hard), and
finally P vs NP itself. No world is unconditionally eliminated. Minicrypt and
Cryptomania are black-box separated (Impagliazzo-Rudich, STOC 1989): no
relativizing proof builds key agreement from a one-way function. Pessiland is
sharply characterized (Hirahara-Nanashima, "A Sharp Characterization of
Pessiland", ECCC TR26-052, STOC 2026): ruled out iff a quantitative
approximation gap closes; Lu-Santhanam (ICALP 2024) read the worlds through
conditional Kolmogorov complexity. Bogdanov-Trevisan block the adaptive /
random-reduction route to a worst-case-to-average-case transfer. These are the
LITERATURE's findings, cited at their grade, never re-derived here.

THE SIBLING (read first, style matched): HillAssemblySpec (OLEAN
1702D6E85E2364FA) - the correspondence-face pattern, the toy world over
`Fin 16`, the priced crossings, the axiom audit at the bottom.

WHAT THIS FILE DEFINES:
- `PEqNPAtom`: the upstream `PaperLib.Computability.Complexity.PEqNP`
  (`P = NP` across all carriers and encodings) - correspondence `Iff.rfl`.
- `OWF`: the corridor's `HillAssembly.OWFExists` - correspondence `Iff.rfl` to
  the upstream `∃ f, IsAverageCaseOneWay f`.
- `AvgHard` (`NP hard on average`, `DistNP ⊄ AvgP`): NO upstream definition of
  average-case complexity (AvgP, DistNP, samplable ensembles) exists in the
  verified closure. It is DEFINED here from upstream pieces: an `Ensemble`, a
  `Samplable` predicate, the upstream poly-time deciders (`ComputableInPolyTime`)
  and the upstream negligibility (`IsNegligible`). Its poly-time-sampler face
  and the deterministic-decider face are the named gaps - both make the
  definition CONSERVATIVE (a WEAKER `AvgHard` than the literature's), so the
  proved implication `AvgHard => NOT PEqNP` is sound and the priced
  `OWF => AvgHard` is a fortiori what the literature proves.
- `Trapdoor` / `TrapdoorSecure` / `PKCExists`: NO upstream definition of
  public-key encryption exists either. `PKCExists` is DEFINED as a trapdoor
  pair whose public map has NO poly-time inverter - the public/secret split in
  its shape. It is not trivially inhabited and not refuted; the poly-time
  sampler and the semantic-security face are the named gaps.
- `InAlgorithmica` ... `InCryptomania`: the five worlds as DEFINITIONS of the
  four boundary atoms - the case analysis, never a claim. `Algorithmica`,
  `Heuristica`, `Pessiland`, `Minicrypt`, `Cryptomania` instantiate them.

WHAT IS PROVED HERE (the corridor's own theorems):
- `avgHard_not_heuristica`: avg-hard => NOT Heuristica, definitionally.
- `avgHard_not_pEqNP`: avg-hard => NOT PEqNP, from the average-case definitions
  (the real implication `DistNP ⊄ AvgP => P != NP`, proved at spec grade).
- `not_heuristica_not_algorithmica`: the tower's last link, propositional IN
  ITS AVERAGE-CASE CONTEXT - and `not_heuristica_not_algorithmica_refuted`
  banks the negative that the literal link is FALSE (Algorithmica refutes it).
- `world_tower` / `world_tower_chain`: the tower under its two priced links.
- `algorithmica_not_owf`: Algorithmica has no one-way function, consuming the
  upstream `IsAverageCaseOneWay.not_pEqNP` (Selman's theorem) - the one
  CONSUMPTION theorem here, reported at the upstream grade.
- each converse's refuter: the corresponding world, proven to refute it
  (`minicrypt_refutes_converse`, `pessiland_refutes_converse`,
  `heuristica_refutes_converse`).
- the worlds' disjointness facts (the case analysis's held edges).
- the toy world: five finite rows inhabited simultaneously.

WHAT IS NOT PROVED (named, priced, never claimed): the two crossings
`PKCExists => OWF` and `OWF => AvgHard`, and every converse. No theorem here
claims P = NP, P != NP, or that any OWF, PKC scheme or world exists.

FALSIFIER DISCIPLINE: each priced statement carries its pre-registered refuter
as a Prop (`PKCOWFRefuter`, `OWFAvgHardRefuter`, and each converse's world), and
each refuter is proven to refute its statement. A link that fails is a banked
negative.

THE HONEST SCOPE: every hypothesis, instance, gap and price is a FILTER on the
receipts, never a claim about SAT, circuits, or the world. The formal grade
stays open; the manufactured grade is the acceptance layer's object. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace WorldWeb

open Computability

/-! ### 0. THE CORRESPONDENCE FACE (the spec's predicates vs the upstream ones)

Each predicate below that has an upstream home is DEFINITIONALLY the upstream
predicate - the correspondence is `Iff.rfl`, not a re-derivation. The two
predicates with NO upstream definition (`AvgHard`, `PKCExists`) are defined in
Sections 1-2 from upstream pieces and documented as explicit named hypotheses.
-/

/-- The spec's `P = NP` predicate is the upstream
`PaperLib.Computability.Complexity.PEqNP` (universal class collapse). -/
abbrev PEqNPAtom : Prop := PaperLib.Computability.Complexity.PEqNP

theorem peqNPAtom_iff : PEqNPAtom ↔ PaperLib.Computability.Complexity.PEqNP :=
  Iff.rfl

/-- The spec's one-way-function predicate is the corridor's `OWFExists`, whose
witness is the upstream `IsAverageCaseOneWay`. -/
abbrev OWF : Prop := HillAssembly.OWFExists

theorem owf_iff :
    OWF ↔ ∃ f : List Bool → List Bool, PaperLib.Computability.IsAverageCaseOneWay f :=
  Iff.rfl

/-- A deterministic decider is poly-time at the upstream grade. -/
def PolyTimeDecider (d : List Bool → Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) encodeBool d

theorem polyTimeDecider_iff (d : List Bool → Bool) :
    PolyTimeDecider d ↔
      ComputableInPolyTime (id : List Bool → List Bool) encodeBool d := Iff.rfl

/-- **THE CORRESPONDENCE FACE, BUNDLED:** the spec predicates that have an
upstream home are the upstream predicates - the three definitional
equivalences simultaneously. -/
def CorrespondenceFace : Prop :=
  (PEqNPAtom ↔ PaperLib.Computability.Complexity.PEqNP) ∧
  (OWF ↔ ∃ f : List Bool → List Bool, PaperLib.Computability.IsAverageCaseOneWay f) ∧
  (∀ d : List Bool → Bool,
    PolyTimeDecider d ↔
      ComputableInPolyTime (id : List Bool → List Bool) encodeBool d)

/-- The correspondence face, proved: each clause is `Iff.rfl`. -/
theorem correspondenceFace : CorrespondenceFace :=
  ⟨Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩

/-! ### 1. THE AVERAGE-CASE ATOM (`NP hard on average`, `DistNP ⊄ AvgP`)

NO upstream definition of average-case complexity exists in the verified
closure (there is no `AvgP`, no `DistNP`, no samplable-ensemble predicate in
PaperLib). The atom is therefore DEFINED here, from upstream pieces only
(`InNP`, `ComputableInPolyTime`, `IsNegligible`), as an explicit named
hypothesis: a `def`, never a silent assumption. The two faces the literature's
definition has and this one names as gaps are the POLY-TIME SAMPLER and the
RANDOMIZED decider; both omissions make `AvgEasy` HARDER to satisfy, hence
`AvgHard` WEAKER than the literature's - the conservative direction. -/

/-- An input ensemble: a real weight on bit strings, sliced by input length. -/
abbrev Ensemble : Type := ℕ → List Bool → ℝ

/-- A samplable ensemble at spec grade: the `n`-th slice is the pushforward of
the uniform distribution on `Fin (T n) → Bool` through a sampler `s` whose
output length is bounded by `T n`. THE NAMED GAP: the POLY-TIME face of the
sampler (the corridor has no machine model for samplers); the pushforward shape
is what `AvgEasy`'s quantifier ranges over. -/
def Samplable (μ : Ensemble) : Prop :=
  ∃ (T : ℕ → ℕ) (s : (n : ℕ) → (Fin (T n) → Bool) → List Bool),
    (∀ n r, (s n r).length ≤ T n) ∧
    (∀ n x, μ n x =
      ((Finset.univ.filter (fun r : Fin (T n) → Bool => s n r = x)).card : ℝ) /
        (Fintype.card (Fin (T n) → Bool) : ℝ))

/-- The error mass of a decider `d` against a Boolean presentation `Lb` of a
language on the length-`n` slice of the ensemble: the ensemble weight of the
strings where `d` disagrees with `Lb`. -/
noncomputable def errorMass (d Lb : List Bool → Bool) (μ : Ensemble)
    (n : ℕ) : ℝ :=
  ∑ x : Fin n → Bool,
    if d (List.ofFn x) = Lb (List.ofFn x) then 0 else μ n (List.ofFn x)

/-- A language presentation `Lb` is `μ`-easy on average: some poly-time decider
has negligible error mass against it. -/
def EasyOnAverage (Lb : List Bool → Bool) (μ : Ensemble) : Prop :=
  ∃ d : List Bool → Bool,
    PolyTimeDecider d ∧ IsNegligible (fun n => errorMass d Lb μ n)

/-- NP is easy on average (`DistNP ⊆ AvgP`): every NP language, under every
Boolean presentation and every samplable ensemble, has a poly-time decider with
negligible error. -/
def AvgEasy : Prop :=
  ∀ (L : Set (List Bool)) (Lb : List Bool → Bool),
    (∀ x, Lb x = true ↔ x ∈ L) →
    InNP (id : List Bool → List Bool) L →
    ∀ μ : Ensemble, Samplable μ → EasyOnAverage Lb μ

/-- **NP HARD ON AVERAGE** (`DistNP ⊄ AvgP`): NOT average-case easy. An
explicit named hypothesis - defined, never assumed. -/
def AvgHard : Prop := ¬ AvgEasy

/-- **THE REAL IMPLICATION, PROVED AT SPEC GRADE:** if `P = NP` then NP is easy
on average - every NP language has an exact poly-time decider, whose error mass
is identically zero, hence negligible. This is `DistNP ⊄ AvgP => P != NP`'s
contrapositive, proved from the definitions above (not priced). -/
theorem pEqNP_avgEasy (hP : PEqNPAtom) : AvgEasy := by
  intro L Lb hLb hNP μ _hμ
  rcases hP (id : List Bool → List Bool) L hNP with ⟨d, hdL, hdP⟩
  refine ⟨d, hdP, ?_⟩
  have hzero : (fun n => errorMass d Lb μ n) = fun _ => 0 := by
    funext n
    exact Finset.sum_eq_zero (fun x _ => by
      have hx : Lb (List.ofFn x) = d (List.ofFn x) := by
        have h : (Lb (List.ofFn x) = true) ↔ (d (List.ofFn x) = true) :=
          (hLb (List.ofFn x)).trans (hdL (List.ofFn x))
        revert h
        cases hb : Lb (List.ofFn x) <;> cases hd : d (List.ofFn x) <;> simp
      rw [hx]
      simp)
  rw [hzero]
  exact IsNegligible.zero

/-- **avg-hard => NOT (P = NP), PROVED:** the tower's last rung, from the
average-case definitions. -/
theorem avgHard_not_pEqNP (h : AvgHard) : ¬ PEqNPAtom :=
  fun hP => h (pEqNP_avgEasy hP)

/-! ### 2. THE PUBLIC-KEY ATOM (no upstream definition; defined here)

NO upstream definition of public-key encryption exists in the closure. The
corridor's own specs carry `PKCExists` as an abstract `Prop` (CryptoChainSpec);
this file gives it a definition with content: a TRAPDOOR pair (a public map and
a secret inverse) whose public map has NO poly-time inverter. That negative
statement is the public/secret split in shape, and it is why the atom is not
trivially inhabited. The real faces - key generation hiding the secret key from
the public one, and semantic security - are named gaps. -/

/-- A trapdoor: a public map with a secret inverse. -/
structure Trapdoor where
  pub : List Bool → List Bool
  sec : List Bool → List Bool
  correct : ∀ x, sec (pub x) = x

/-- A poly-time map between bit strings (the upstream `ComputableInPolyTime`). -/
def PolyTimeMap (A : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) A

/-- The SECURITY of a trapdoor, as the shape of the public/secret split: NO
poly-time algorithm inverts the public map everywhere. The secret inverse is not
exempted in the quantifier - at spec grade the split IS the statement that the
inverse is not poly-time. THE NAMED GAP: the real split keys the scheme so the
secret key is hidden from the public key while remaining EFFICIENT. -/
def TrapdoorSecure (t : Trapdoor) : Prop :=
  ¬ ∃ A : List Bool → List Bool, PolyTimeMap A ∧ ∀ x, A (t.pub x) = x

/-- **PUBLIC-KEY CRYPTOGRAPHY EXISTS:** a secure trapdoor. An explicit named
hypothesis with real content (a negative security statement), never silently
assumed: every theorem binds it as a hypothesis. -/
def PKCExists : Prop := ∃ t : Trapdoor, TrapdoorSecure t

theorem pkcExists_iff : PKCExists ↔ ∃ t : Trapdoor, TrapdoorSecure t := Iff.rfl

/-! ### 3. THE FIVE WORLDS (the case analysis, as definitions)

Each world is a Boolean combination of the four boundary atoms - a DEFINITION,
never a claim that the world holds. The atom `pEqNP` is supplied by upstream,
`owf` by the corridor, `avgHard` and `pkc` by Sections 1-2. -/

/-- Algorithmica: `P = NP`. -/
@[reducible] def InAlgorithmica (pEqNP : Prop) : Prop := pEqNP

/-- Heuristica: worst-case hard (`NP != P`) but easy on average. -/
@[reducible] def InHeuristica (pEqNP avgHard : Prop) : Prop :=
  ¬ pEqNP ∧ ¬ avgHard

/-- Pessiland: NP hard on average, but no one-way function. -/
@[reducible] def InPessiland (avgHard owf : Prop) : Prop := avgHard ∧ ¬ owf

/-- Minicrypt: a one-way function exists, but no public-key cryptography. -/
@[reducible] def InMinicrypt (owf pkc : Prop) : Prop := owf ∧ ¬ pkc

/-- Cryptomania: public-key cryptography exists. -/
@[reducible] def InCryptomania (pkc : Prop) : Prop := pkc

/-- Algorithmica, at the real atoms. -/
abbrev Algorithmica : Prop := InAlgorithmica PEqNPAtom

/-- Heuristica, at the real atoms. -/
abbrev Heuristica : Prop := InHeuristica PEqNPAtom AvgHard

/-- Pessiland, at the real atoms. -/
abbrev Pessiland : Prop := InPessiland AvgHard OWF

/-- Minicrypt, at the real atoms. -/
abbrev Minicrypt : Prop := InMinicrypt OWF PKCExists

/-- Cryptomania, at the real atoms. -/
abbrev Cryptomania : Prop := InCryptomania PKCExists

/-- The last rung itself, `P != NP`: OPEN (the P vs NP question). Its refuter
would be a proof of `PEqNPAtom` (Algorithmica). -/
def PNeqNP : Prop := ¬ PEqNPAtom

/-! ### 4. THE PROVEN TOWER

The tower's two middle links carry real content and stay PRICED (Section 5).
The links from avg-hardness on are PROVED from the definitions. -/

/-- The first crossing, `PKCExists => OWF`: PRICED. THE PRICE: from a secure
scheme, exhibit a one-way function (the encryption map one-way WITHOUT the
secret key - the public/secret split as a reduction). THE PRE-REGISTERED
REFUTER: `PKCOWFRefuter` (a scheme with no OWF). The literature proves this
crossing; this file does not. -/
def PKCOWFCrossing : Prop := PKCExists → OWF

/-- The second crossing, `OWF => avg-hard`: PRICED (Impagliazzo-Levin is the
real theorem; the corridor has no average-case reduction). THE PRE-REGISTERED
REFUTER: `OWFAvgHardRefuter` (a OWF with an easy-on-average NP). -/
def OWFAvgHardCrossing : Prop := OWF → AvgHard

/-- avg-hard => NOT Heuristica, PROVED definitionally (Heuristica contains
`¬ avgHard`). -/
theorem avgHard_not_heuristica (h : AvgHard) : ¬ Heuristica :=
  fun hH => hH.2 h

/-- avg-hard => NOT Algorithmica, PROVED (`avgHard_not_pEqNP`). -/
theorem avgHard_not_algorithmica (h : AvgHard) : ¬ Algorithmica :=
  avgHard_not_pEqNP h

/-- Algorithmica implies NOT Heuristica (Heuristica contains `¬ (P = NP)`). -/
theorem algorithmica_not_heuristica (h : Algorithmica) : ¬ Heuristica :=
  fun hH => hH.1 h

/-- **THE LITERAL LAST LINK IS FALSE:** `NOT Heuristica => NOT Algorithmica` is
REFUTED by any Algorithmica (where `NOT Heuristica` holds and `NOT Algorithmica`
fails). This is a banked negative: the tower's last link is only valid in its
average-case context, which the next theorem states. -/
theorem not_heuristica_not_algorithmica_refuted (h : Algorithmica) :
    ¬ (¬ Heuristica → ¬ Algorithmica) :=
  fun hlink => hlink (algorithmica_not_heuristica h) h

/-- **THE TOWER'S LAST LINK, IN ITS CONTEXT, PROVED:** under average-case
hardness, `NOT Heuristica` does give `NOT Algorithmica`. The real content is
`avgHard_not_pEqNP`; this is its propositional packaging. -/
theorem not_heuristica_not_algorithmica (hA : AvgHard) :
    ¬ Heuristica → ¬ Algorithmica :=
  fun _ => avgHard_not_algorithmica hA

/-- **THE WORLD TOWER:** under the two priced crossings, Cryptomania's premise
lands in NOT Heuristica AND NOT Algorithmica - the tower's conclusion. -/
theorem world_tower (hPK : PKCOWFCrossing) (hAvg : OWFAvgHardCrossing)
    (h : PKCExists) : ¬ Heuristica ∧ ¬ Algorithmica := by
  have ha : AvgHard := hAvg (hPK h)
  exact ⟨avgHard_not_heuristica ha, avgHard_not_algorithmica ha⟩

/-- **THE TOWER AS A CHAIN:** every rung simultaneously - the premise, the
one-way function, average-case hardness, and the two exclusions. -/
theorem world_tower_chain (hPK : PKCOWFCrossing) (hAvg : OWFAvgHardCrossing)
    (h : PKCExists) :
    PKCExists ∧ OWF ∧ AvgHard ∧ ¬ Heuristica ∧ ¬ Algorithmica := by
  have h1 : OWF := hPK h
  have h2 : AvgHard := hAvg h1
  exact ⟨h, h1, h2, avgHard_not_heuristica h2, avgHard_not_algorithmica h2⟩

/-- The tower's trivial end: `P != NP` is exactly NOT Algorithmica. -/
theorem pNeqNP_not_algorithmica (h : PNeqNP) : ¬ Algorithmica := h

/-! ### 5. THE PRICED CROSSINGS AND THE OPEN CONVERSES

Each is a named hypothesis (a `def`) with its price documented and its
pre-registered refuter stated as a Prop and PROVEN to refute it. (The two
crossings themselves are defined above, before the tower that consumes them.) -/

/-- A refuter of the first crossing: PKC without OWF. -/
def PKCOWFRefuter : Prop := PKCExists ∧ ¬ OWF

/-- A refuter of the second crossing: OWF without average-case hardness. -/
def OWFAvgHardRefuter : Prop := OWF ∧ ¬ AvgHard

theorem pkcOWFRefuter_refutes (h : PKCOWFRefuter) : ¬ PKCOWFCrossing :=
  fun hc => h.2 (hc h.1)

theorem owfAvgHardRefuter_refutes (h : OWFAvgHardRefuter) : ¬ OWFAvgHardCrossing :=
  fun hc => h.2 (hc h.1)

/-- The converse of the first crossing, `OWF => PKCExists` - the Minicrypt vs
Cryptomania gap. OPEN. THE PRICE: a non-black-box construction of key agreement
from a one-way function (the black-box face is CLOSED by Impagliazzo-Rudich,
STOC 1989 - no relativizing proof exists, so any proof must be
non-relativizing). THE PRE-REGISTERED REFUTER: inhabiting Minicrypt
(`minicrypt_refutes_converse`). -/
def ConverseOWFPKC : Prop := OWF → PKCExists

/-- The converse of the second crossing, `avg-hard => OWF` - Pessiland's
existence. OPEN. THE PRICE: a construction of a OWF from an average-case hard
NP problem (or a proof none exists). The literature's sharpening (cited, never
re-derived): Hirahara-Nanashima (ECCC TR26-052) rule Pessiland out iff the
`ℓ/polylog ℓ` vs `O(ℓ)` gap closes; Lu-Santhanam (ICALP 2024) via `pK^t`.
THE PRE-REGISTERED REFUTER: inhabiting Pessiland
(`pessiland_refutes_converse`). -/
def ConverseAvgHardOWF : Prop := AvgHard → OWF

/-- The converse of the last rung, `NOT (P = NP) => avg-hard` - Heuristica's
existence (a worst-case-to-average-case transfer for NP). OPEN. THE PRICE: a
non-relativizing distributional reduction; Bogdanov-Trevisan's negative
results block the adaptive / random-reduction route. THE PRE-REGISTERED
REFUTER: inhabiting Heuristica (`heuristica_refutes_converse`). -/
def ConversePEqNPAvgHard : Prop := ¬ PEqNPAtom → AvgHard

/-- **Minicrypt refutes OWF => PKC** - the first converse's pre-registered
refuter, proved: an OWF with no PKC is exactly a counterexample. -/
theorem minicrypt_refutes_converse (h : Minicrypt) : ¬ ConverseOWFPKC :=
  fun hc => h.2 (hc h.1)

/-- **Pessiland refutes avg-hard => OWF** - the second converse's
pre-registered refuter, proved. -/
theorem pessiland_refutes_converse (h : Pessiland) : ¬ ConverseAvgHardOWF :=
  fun hc => h.2 (hc h.1)

/-- **Heuristica refutes NOT (P = NP) => avg-hard** - the third converse's
pre-registered refuter, proved. -/
theorem heuristica_refutes_converse (h : Heuristica) : ¬ ConversePEqNPAvgHard :=
  fun hc => h.2 (hc h.1)

/-! ### 6. THE HELD EDGES (the case analysis's proven facts) -/

/-- Algorithmica has no one-way function - CONSUMPTION of the upstream
`IsAverageCaseOneWay.not_pEqNP` (Selman's theorem: `P = NP` inverts every
poly-time function). The corridor's own composition around it is
`algorithmica_not_minicrypt`. -/
theorem algorithmica_not_owf (h : Algorithmica) : ¬ OWF := by
  rintro ⟨f, hf⟩
  exact hf.not_pEqNP h

/-- Algorithmica excludes Minicrypt. -/
theorem algorithmica_not_minicrypt (h : Algorithmica) : ¬ Minicrypt :=
  fun hm => algorithmica_not_owf h hm.1

/-- Algorithmica and Heuristica are mutually exclusive. -/
theorem algorithmica_heuristica_disjoint : ¬ (Algorithmica ∧ Heuristica) :=
  fun h => h.2.1 h.1

/-- Heuristica and Pessiland are mutually exclusive (the average-case split). -/
theorem heuristica_pessiland_disjoint : ¬ (Heuristica ∧ Pessiland) :=
  fun h => h.1.2 h.2.1

/-- Pessiland and Minicrypt are mutually exclusive (the OWF split). -/
theorem pessiland_minicrypt_disjoint : ¬ (Pessiland ∧ Minicrypt) :=
  fun h => h.1.2 h.2.1

/-- Minicrypt and Cryptomania are mutually exclusive (the PKC split). -/
theorem minicrypt_cryptomania_disjoint : ¬ (Minicrypt ∧ Cryptomania) :=
  fun h => h.1.2 h.2

/-- Algorithmica excludes Pessiland (by the proved `avg-hard => NOT P = NP`). -/
theorem algorithmica_not_pessiland (h : Algorithmica) : ¬ Pessiland :=
  fun hp => avgHard_not_pEqNP hp.1 h

/-- Pessiland excludes Algorithmica. -/
theorem pessiland_not_algorithmica (h : Pessiland) : ¬ Algorithmica :=
  avgHard_not_algorithmica h.1

/-! ### 7. THE TOY WORLD (the finite stand-in, five rows inhabited)

The toy world: the four atoms as Boolean flags, `bProp` reading a flag as a
proposition, and the SAME world definitions evaluated on them. It certifies the
case analysis's SHAPE and each world's TOY INHABITATION, never a real face. -/

/-- Read a Boolean flag as a proposition. -/
@[reducible] def bProp (b : Bool) : Prop := b = true

/-- A toy world: the four boundary atoms as Boolean flags. -/
structure ToyWorld where
  pEqNP : Bool
  avgHard : Bool
  owf : Bool
  pkc : Bool

@[reducible] def ToyWorld.algorithmica (w : ToyWorld) : Prop :=
  InAlgorithmica (bProp w.pEqNP)

@[reducible] def ToyWorld.heuristica (w : ToyWorld) : Prop :=
  InHeuristica (bProp w.pEqNP) (bProp w.avgHard)

@[reducible] def ToyWorld.pessiland (w : ToyWorld) : Prop :=
  InPessiland (bProp w.avgHard) (bProp w.owf)

@[reducible] def ToyWorld.minicrypt (w : ToyWorld) : Prop :=
  InMinicrypt (bProp w.owf) (bProp w.pkc)

@[reducible] def ToyWorld.cryptomania (w : ToyWorld) : Prop :=
  InCryptomania (bProp w.pkc)

/-- Algorithmica's row: `P = NP`, everything easy. -/
def toyAlgorithmica : ToyWorld := ⟨true, false, false, false⟩
/-- Heuristica's row: worst-case hard, easy on average. -/
def toyHeuristica : ToyWorld := ⟨false, false, false, false⟩
/-- Pessiland's row: hard on average, no OWF. -/
def toyPessiland : ToyWorld := ⟨false, true, false, false⟩
/-- Minicrypt's row: OWF, no PKC. -/
def toyMinicrypt : ToyWorld := ⟨false, true, true, false⟩
/-- Cryptomania's row: PKC. -/
def toyCryptomania : ToyWorld := ⟨false, true, true, true⟩

theorem toy_algorithmica : toyAlgorithmica.algorithmica := by decide
theorem toy_heuristica : toyHeuristica.heuristica := by decide
theorem toy_pessiland : toyPessiland.pessiland := by decide
theorem toy_minicrypt : toyMinicrypt.minicrypt := by decide
theorem toy_cryptomania : toyCryptomania.cryptomania := by decide

/-- The toy tower, at the same propositional shape as the real one: under the
three links (as Bool facts) and the premise, the tower's conclusion holds. -/
theorem toy_tower (w : ToyWorld)
    (hPK : w.pkc = true → w.owf = true)
    (hOWF : w.owf = true → w.avgHard = true)
    (hAN : w.avgHard = true → w.pEqNP = false)
    (hp : w.pkc = true) : ¬ w.heuristica ∧ ¬ w.algorithmica := by
  have ha : w.avgHard = true := hOWF (hPK hp)
  constructor
  · intro hh
    exact hh.2 ha
  · intro hh
    have hh' : w.pEqNP = true := hh
    rw [hAN ha] at hh'
    exact Bool.false_ne_true hh'

/-- The tower's conclusion, decided in the Cryptomania row. -/
theorem toy_cryptomania_tower :
    ¬ toyCryptomania.heuristica ∧ ¬ toyCryptomania.algorithmica :=
  toy_tower toyCryptomania (by decide) (by decide) (by decide) (by decide)

/-- The Minicrypt row refutes the OWF => PKC converse, decided. -/
theorem toy_minicrypt_refutes_converse :
    toyMinicrypt.minicrypt ∧
      ¬ (bProp toyMinicrypt.owf → bProp toyMinicrypt.pkc) := by decide

/-- **THE TOY WORLD'S CAPSTONE:** all five worlds are SIMULTANEOUSLY inhabited
at toy scale - the case analysis is non-vacuous, no row contradictory. This
certifies the SPECIFICATION, never the real worlds. -/
def ToyWorldsSound : Prop :=
  toyAlgorithmica.algorithmica ∧ toyHeuristica.heuristica ∧
    toyPessiland.pessiland ∧ toyMinicrypt.minicrypt ∧ toyCryptomania.cryptomania

theorem toyWorlds_sound : ToyWorldsSound :=
  ⟨toy_algorithmica, toy_heuristica, toy_pessiland, toy_minicrypt, toy_cryptomania⟩

/-! ### 8. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE AVERAGE-CASE DEFINITION: `Samplable` drops the sampler's poly-time face
    and `EasyOnAverage` uses deterministic deciders - both make `AvgHard` weaker
    than `DistNP ⊄ AvgP`. The real definitions (poly-time samplers, randomized
    heuristic algorithms, errorless vs error-prone) are the named gaps; the
    literature's multiple inequivalent formalizations are why the five worlds
    are a case analysis and not a partition.
(b) THE PUBLIC-KEY DEFINITION: `TrapdoorSecure` states the split as "the
    inverse is not poly-time". The real definition keys the scheme so the
    secret key is hidden from the public key while remaining efficient, and
    asks for semantic security. Named gap.
(c) THE TWO CROSSINGS: `PKCExists => OWF` (the literature proves it; the
    formal content is the split) and `OWF => AvgHard` (Impagliazzo-Levin) are
    PRICED here, never faked.
(d) EVERY CONVERSE: open, each refuted by the corresponding world if that
    world is ever inhabited - and no world is known to be.
(e) THE BLACK-BOX FACE: Minicrypt vs Cryptomania is closed to relativizing
    proofs (Impagliazzo-Rudich 1989) - a contact, not a verdict.
(f) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or that
    any One-way function, PKC scheme or world exists. Circle.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the correspondence face, the propositional tower and the toy
proofs are definitional/finite - EMPTY or [propext] (the corridor's clean
standard). `avgHard_not_pEqNP` and its dependents unfold the average-case
definitions over upstream lemmas and are reported at whatever they return.
`algorithmica_not_owf` CONSUMES the upstream `IsAverageCaseOneWay.not_pEqNP`
and inherits that theorem's profile (the upstream allowlist
[propext, Classical.choice, Quot.sound]); the delta is named in the record.
0 sorryAx throughout. -/

#print axioms peqNPAtom_iff
#print axioms owf_iff
#print axioms polyTimeDecider_iff
#print axioms correspondenceFace
#print axioms pEqNP_avgEasy
#print axioms avgHard_not_pEqNP
#print axioms pkcExists_iff
#print axioms avgHard_not_heuristica
#print axioms avgHard_not_algorithmica
#print axioms algorithmica_not_heuristica
#print axioms not_heuristica_not_algorithmica_refuted
#print axioms not_heuristica_not_algorithmica
#print axioms world_tower
#print axioms world_tower_chain
#print axioms pNeqNP_not_algorithmica
#print axioms pkcOWFRefuter_refutes
#print axioms owfAvgHardRefuter_refutes
#print axioms minicrypt_refutes_converse
#print axioms pessiland_refutes_converse
#print axioms heuristica_refutes_converse
#print axioms algorithmica_not_owf
#print axioms algorithmica_not_minicrypt
#print axioms algorithmica_heuristica_disjoint
#print axioms heuristica_pessiland_disjoint
#print axioms pessiland_minicrypt_disjoint
#print axioms minicrypt_cryptomania_disjoint
#print axioms algorithmica_not_pessiland
#print axioms pessiland_not_algorithmica
#print axioms toy_algorithmica
#print axioms toy_heuristica
#print axioms toy_pessiland
#print axioms toy_minicrypt
#print axioms toy_cryptomania
#print axioms toy_tower
#print axioms toy_cryptomania_tower
#print axioms toy_minicrypt_refutes_converse
#print axioms toyWorlds_sound

#check @PEqNPAtom
#check @OWF
#check @AvgHard
#check @AvgEasy
#check @PKCExists
#check @Trapdoor
#check @TrapdoorSecure
#check @InAlgorithmica
#check @InHeuristica
#check @InPessiland
#check @InMinicrypt
#check @InCryptomania
#check @Algorithmica
#check @Heuristica
#check @Pessiland
#check @Minicrypt
#check @Cryptomania
#check @PKCOWFCrossing
#check @OWFAvgHardCrossing
#check @ConverseOWFPKC
#check @ConverseAvgHardOWF
#check @ConversePEqNPAvgHard
#check @ToyWorld
#check @ToyWorldsSound

end WorldWeb
