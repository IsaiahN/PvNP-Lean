import SlotIIAtom

/-!
# Frontier-tier inventory + STOC 2026 formalization skeleton

CONDITIONAL-EXTERNAL skeleton only. This file formalizes NO external
theorem, claims NO circuit lower bound, and claims nothing about
P vs NP. Every external statement below is either (a) quoted from a
source opened in-room (clone file read 2026-12-21, or
papers/loop_williams_sources_01.md items 8 and (c)), or (b) carried
as a NAMED hypothesis structure field, labelled with its provenance,
following the transfer-field pattern of lean/WilliamsSourceNotes.lean
(`WilliamsTransferHyp.transfer`, `MurrayWilliamsTransferHyp.transferQuasi`
over `FastSATShape` / `PolySizeShape`). WilliamsSourceNotes is NOT
imported here (standalone against SlotIIAtom only, per room spec);
its shapes are mirrored, not duplicated: the new shapes at the
THR∘THR tier have different runtime/size forms (counting CAPP at
`2^(n - n^{Omega(eps))}` and size `n^{2.5-eps}`), so they are new
fields, not renames of `FastSATShape`/`PolySizeShape`.

## Tier inventory (record: papers/loop_frontiertier_01.md)

Tier A, ACC0∘THR decision SAT, EXISTS FORMALIZED in the read-only
clone C:\Users\Admin\Desktop\decode\cslib-frontier-latest at commit
4e305867, file
CslibFrontier/Computability/Circuit/Boolean/SymAnd/ACC0/ThrSAT.lean.
Exact main signature (lines 761-771, quoted signature head):

  theorem exists_accThrSAT_decider (m d : ℕ) :
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, AccThrCircuit n 1) → Bool)
          (T S : (Σ n, AccThrCircuit n 1) → ℕ),
          ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool T S ∧
          (∀ c, c.2.topDepth ≤ d →
            ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ x : BitString c.1, c.2.eval m x 0 = true)) ∧
          ∃ M : ℕ, ∀ c, c.2.topDepth ≤ d →
            ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M

Clone's own scope note (ThrSAT.lean lines 26-36 and 755-758): this is
the DECISION (SAT) form; the stronger COUNTING (#SAT) theorem of
[Williams2014Thr] Theorem 1.2 via `2ℓ` symmetric `Bit_i` circuits
"remains open". Decision-vs-counting is the Tier A boundary.

Companion Tier A lower-bound consequence, same clone, file
.../SymAnd/ACC0/NQuasiPNotACC0Thr.lean line 203-204:

  theorem not_forall_NQuasiP_mem_ACC0Thr :
      ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr

(a `κ = 1` case of `not_forall_NQuasiP_quasiPoly_ACC0Thr`, line 177,
against quasi-polynomial-size ACC0Thr circuits; Murray-Williams
Theorem 1.3 shape). These clone types (AccThrCircuit, NQuasiP,
ACC0Thr, ComputableInOWithOutput) are NOT imported here; Tier A is
ported below as a hypothesis shape over abstract circuit/inputLen
parameters (`AccThrDeciderHyp`), kernel-clean to bind, with the
clone binding left to the transfer room.

Tier B, THR∘THR depth-2 (Chen-Tal-Wang, STOC 2026,
DOI 10.1145/3798129.3800802, pp. 874-885, ECCC TR26-039):
USER-SUPPLIED-VERBATIM until opened in-room (fetch outcomes in
papers/loop_frontiertier_01.md: Semantic Scholar API abstract
OPENED this pass; ACM DOI landing page OPENED as citation only,
full text FETCH FAILED; ECCC report page BLOCKED by institute
maintenance page; author homepages OPENED, paper text not on them).
Nothing below upgrades the user-supplied statements on the basis
of snippets. User-supplied forms carried here:
- Thm 1.2 (algorithm): deterministic algorithm for CAPP for
  Phi2∘THR_{O(n^{2.5-eps})}∘THR, error o(1), in
  O(2^{n - n^{O(eps)}}) time. (Phi2 = XOR of two circuits, per the
  task's problem shape; abstract opened via Semantic Scholar says
  "estimating the acceptance probability of an XOR of two
  n^{2.5-eps}-size THR∘THR circuits" in `2^{n - n^{Omega(eps)}}`
  time, corroborating the shape, not the theorem numbering.)
- Thm 1.1 (lower bound): some f in E^NP is not in
  n^{2.5-eps} THR∘THR (same for SYM∘THR).
Both are NAMED conditional hypotheses below (`CappThrThrHyp`,
`ThrThrLowerHyp`); no proof claim.

Tier C, full TC0: OPEN PROBLEM, named only. Opened source
(papers/loop_williams_sources_01.md (c), Williams survey slides):
"ACC0 is contained in TC0 is contained in NC1" and "Big Open
Problem: NEXP not in TC0, or even E^NP not in TC0 (Although we
believe P is not in TC0)". No full-TC0 fast SAT/CAPP algorithm and
no TC0 lower bound is claimed anywhere here; Tier C needs are
carried as an uninhabited named hypothesis shape (`Tc0OpenHyp`).

## Bridge mapping (which tier each bridge verdict needs)

- B3 checker field: Tier A. A fast decision checker at ACC0∘THR
  tier exists formalized in the clone (`exists_accThrSAT_decider`);
  porting its statement shape as `AccThrDeciderHyp` is kernel-clean.
- THR∘THR depth-2 verdicts (CAPP algorithm / size lower bound):
  Tier B, paper-conditional (`CappThrThrHyp` / `ThrThrLowerHyp`,
  USER-SUPPLIED-VERBATIM provenance).
- Any TC0-grade verdict (NEXP⊄TC0 / E^NP⊄TC0 shapes): Tier C,
  OPEN (`Tc0OpenHyp`, no instance claimed).
Formalized as `bridgeTier` below so transfer rooms cite one name.
-/

namespace FrontierTierShadow

/-! ## Tier A port shape (ACC0∘THR decision decider)

Abstract port of the clone signature quoted in the header: same
existential order and constants (`0 < ε < δ < 1`, `0 < c₀`, trailing
`∃ M` with `(T c : ℝ) ≤ M * 2^(inputLen - c₀ * inputLen^δ) + M`),
over abstract `Circ`/`inputLen`/`evalSat` parameters. The clone
binding (`AccThrCircuit`, `encAccThrCircuit`, topDepth ≤ d,
encoding-length ≤ 2^(n^ε) gate) is the transfer room's port; the
size gate is folded into the `evalSat`-side guard field `guarded`
so the shape stays a pure hypothesis. DECISION only: no counting
(#SAT) field exists here, matching the clone's open #SAT note. -/

structure AccThrDeciderHyp (Circ : Type) (inputLen : Circ → Nat)
    (evalSat : Circ → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : Circ → Bool) (T : Circ → Nat),
      (∀ c, decideSAT c = true ↔ evalSat c) ∧
      ∃ M : Nat, ∀ c,
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- CONDITIONAL derivation from the named Tier A field only. -/
theorem accThr_decider_conditional {Circ : Type} {inputLen : Circ → Nat}
    {evalSat : Circ → Prop} (H : AccThrDeciderHyp Circ inputLen evalSat) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : Circ → Bool) (T : Circ → Nat),
        (∀ c, decideSAT c = true ↔ evalSat c) ∧
        ∃ M : Nat, ∀ c,
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M :=
  H.exists_decider

/-! ## Tier B circuit datatype: minimal THR∘THR and XOR of two

Integer-weight linear threshold gate over `n` Boolean inputs, one
hidden layer of `h` such gates, one output threshold gate over the
hidden outputs (depth-2 composition THR∘THR), and the XOR of two
such circuits (the Phi2 shape in the user-supplied Thm 1.2, and the
"XOR of two ... THR∘THR circuits" of the opened abstract). This is
a minimal problem-shape datatype for the CAPP statement, not a
faithful formalization of the paper's circuit model (fan-in, weight
bit-length, and size measure conventions are NOT modelled; the size
`n^{2.5-eps}` gate enters only through the abstract `ThrThrSizeShape`
below). -/

/-- One integer-weight linear threshold gate: `w ⋅ x ≥ t`. -/
structure ThrGate (n : Nat) where
  w : Fin n → Int
  t : Int

namespace ThrGate

/-- Boolean evaluation of a threshold gate on assignment `x`. -/
def eval {n : Nat} (g : ThrGate n) (x : Fin n → Bool) : Bool :=
  decide (g.t ≤ ∑ i, g.w i * (if x i then (1 : Int) else 0))

end ThrGate

/-- Depth-2 THR∘THR circuit: `h` hidden threshold gates feeding one
output threshold gate. -/
structure ThrThr2 (n h : Nat) where
  hidden : Fin h → ThrGate n
  outW : Fin h → Int
  outT : Int

namespace ThrThr2

/-- Depth-2 evaluation: hidden layer first, then the output gate. -/
def eval {n h : Nat} (C : ThrThr2 n h) (x : Fin n → Bool) : Bool :=
  decide (C.outT ≤ ∑ j, C.outW j * (if C.hidden j |>.eval x then (1 : Int) else 0))

end ThrThr2

/-- Phi2 shape: XOR of two THR∘THR circuits (acceptance-counting
input of the Tier B CAPP problem shape). -/
structure XorThrThr2 (n h : Nat) where
  left : ThrThr2 n h
  right : ThrThr2 n h

namespace XorThrThr2

def eval {n h : Nat} (C : XorThrThr2 n h) (x : Fin n → Bool) : Bool :=
  xor (C.left.eval x) (C.right.eval x)

/-- Counting acceptance: number of assignments `x : Fin n → Bool`
on which the XOR circuit accepts. This is the exact quantity CAPP
estimates; no approximation is taken here. -/
def acceptCount {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  (Finset.univ.filter (fun x => C.eval x = true)).card

/-- Acceptance probability shadow: `acceptCount / 2^n` as a real. -/
noncomputable def acceptProb {n h : Nat} (C : XorThrThr2 n h) : ℝ :=
  (C.acceptCount : ℝ) / (2 : ℝ) ^ n

theorem acceptCount_le {n h : Nat} (C : XorThrThr2 n h) :
    C.acceptCount ≤ 2 ^ n := by
  unfold acceptCount
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [Fintype.card_bool, Fintype.card_fin]

theorem acceptProb_nonneg {n h : Nat} (C : XorThrThr2 n h) :
    0 ≤ C.acceptProb := by
  unfold acceptProb
  positivity

theorem acceptProb_le_one {n h : Nat} (C : XorThrThr2 n h) :
    C.acceptProb ≤ 1 := by
  unfold acceptProb
  rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  exact_mod_cast C.acceptCount_le

end XorThrThr2

/-! ## Tier B runtime and size shadows

`CappRuntimeShape` mirrors the clone's Tier A bound form
`(T c : ℝ) ≤ M * 2^(n - c₀ * n^δ) + M` with `0 < ε < δ < 1`,
`0 < c₀`, constants suppressed into `M`: an abstract shadow of the
user-supplied `O(2^{n - n^{O(eps)}})` form (`ε` records the
exponent slack; the `O(.)`/`Ω(.)` content of the external statement
is NOT reproduced or proved here). `ThrThrSizeShape` is the
analogous real-exponent shadow of the size bound `n^{2.5-eps}` for
some `eps > 0`; `NoThrThrSizeShape` is its negation, mirroring
`WilliamsSourceNotes.NoPolySizeShape` at the Tier B size exponent. -/

/-- Skeleton shadow of the fast CAPP runtime `O(2^(n - n^{O(eps))})`:
some `0 < ε < δ < 1`, `0 < c₀`, constant `M`, with
`t n ≤ M * 2^(n - c₀ * n^δ) + M` (real shadow, constants suppressed). -/
def CappRuntimeShape (t : Nat → Nat) : Prop :=
  ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ M : Nat, ∀ n,
      (t n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- Skeleton shadow of "size at most `n^(2.5-eps)` for some `eps > 0`". -/
def ThrThrSizeShape (s : Nat → Nat) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n, (s n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2 - ε)

/-- Negated Tier B size shadow (shape only; defines no circuit class). -/
def NoThrThrSizeShape (s : Nat → Nat) : Prop :=
  ¬ ThrThrSizeShape s

/-! ## Tier B named hypotheses (USER-SUPPLIED-VERBATIM provenance)

`CappThrThrHyp` mirrors `WilliamsTransferHyp` field style: an
estimator for `acceptProb` of an `XorThrThr2` instance, an absolute
error function tending to `0` (the `o(1)` of the user-supplied
Thm 1.2), and the `CappRuntimeShape` runtime field. No instance is
claimed and the algorithm is not constructed. `ThrThrLowerHyp`
mirrors the `transfer` field: fast CAPP runtime implies the negated
size shadow (the Williams-method step of the user-supplied Thm 1.1
shape, for THR∘THR; the SYM∘THR variant of Thm 1.1 is the same
field shape with a SYM size shadow, not modelled here). -/

structure CappThrThrHyp where
  estimate : ∀ {n h : Nat}, XorThrThr2 n h → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  fast : CappRuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ {n h : Nat} (C : XorThrThr2 n h),
    |estimate C - C.acceptProb| ≤ err n

/-- CONDITIONAL derivation: the runtime field of the named
Tier B hypothesis only. Asserts no actual algorithm. -/
theorem capp_runtime_conditional (H : CappThrThrHyp) :
    CappRuntimeShape H.runtime :=
  H.fast

/-- CONDITIONAL derivation: accuracy of the named estimator field
only, against the exact `acceptProb` defined above. -/
theorem capp_accurate_conditional (H : CappThrThrHyp) {n h : Nat}
    (C : XorThrThr2 n h) :
    |H.estimate C - C.acceptProb| ≤ H.err n :=
  H.accurate C

/-- CONDITIONAL-EXTERNAL hypothesis field for the Chen-Tal-Wang
Thm 1.1 shape (user-supplied): fast CAPP runtime implies no
`n^{2.5-eps}` THR∘THR size shadow. Named, not inhabited. -/
structure ThrThrLowerHyp (t s : Nat → Nat) where
  transfer : CappRuntimeShape t → NoThrThrSizeShape s

/-- CONDITIONAL derivation from the named field only. -/
theorem thrthr_lower_conditional {t s : Nat → Nat}
    (H : ThrThrLowerHyp t s) (h : CappRuntimeShape t) :
    NoThrThrSizeShape s :=
  H.transfer h

/-- Combined Tier B conditional: from the named CAPP hypothesis and
the named transfer hypothesis, the negated size shadow. This is
hypothesis composition only; it proves neither the algorithm nor
the lower bound. -/
theorem thrthr_combined_conditional (Hc : CappThrThrHyp)
    (Hl : ThrThrLowerHyp Hc.runtime s) :
    NoThrThrSizeShape s :=
  Hl.transfer Hc.fast

/-! ## Tier C named open shape (full TC0)

No TC0 circuit class is defined here. `Tc0SeparationShape` is the
abstract negation shape "some size level has no TC0 representation",
mirroring `NoPolySizeShape`; `Tc0OpenHyp` carries it as a named
field over an abstract `hasTc0` predicate. OPEN PROBLEM per the
opened Williams slides quote in the header: no instance of this
structure is claimed, and no Tier C algorithm or lower bound is
asserted anywhere in this file. Addendum (loop_frontiertier_02):
the Tier B2 sine-activation depth-2 network win-win previewed in
the Williams Allen Distinguished Lecture 2024 transcript
(USER-SUPPLIED-TRANSCRIPT, gist only) does NOT change this Tier C
status: depth-2 sine nets are a subclass pattern of threshold
networks, not full TC0, so no TC0 algorithm or TC0 lower bound
follows from that item either. -/

/-- Abstract TC0 separation shape over a representation predicate. -/
def Tc0SeparationShape (hasTc0 : Nat → Prop) : Prop :=
  ¬ ∀ n, hasTc0 n

/-- NAMED OPEN hypothesis shape (Tier C). Uninhabited claim: none. -/
structure Tc0OpenHyp (hasTc0 : Nat → Prop) where
  openStatement : Tc0SeparationShape hasTc0

/-- CONDITIONAL derivation from the named Tier C field only. -/
theorem tc0_open_conditional {hasTc0 : Nat → Prop} (H : Tc0OpenHyp hasTc0) :
    Tc0SeparationShape hasTc0 :=
  H.openStatement

/-! ## Bridge tier mapping

One citable name per bridge verdict need (see header): B3 checker
feeds on the Tier A decider shape; THR∘THR verdicts feed on Tier B
(paper-conditional); TC0-grade verdicts feed on Tier C (open). -/

inductive FrontierTier where
  | accThr
  | thrThr
  | tc0
deriving DecidableEq, Repr

inductive BridgeNeed where
  | b3Checker
  | thrThrVerdict
  | tc0Verdict
deriving DecidableEq, Repr

/-- The tier each bridge need must be discharged at. -/
def bridgeTier : BridgeNeed → FrontierTier
  | .b3Checker => .accThr
  | .thrThrVerdict => .thrThr
  | .tc0Verdict => .tc0

theorem bridgeTier_b3Checker : bridgeTier .b3Checker = .accThr := rfl

theorem bridgeTier_thrThrVerdict : bridgeTier .thrThrVerdict = .thrThr := rfl

theorem bridgeTier_tc0Verdict : bridgeTier .tc0Verdict = .tc0 := rfl

/-- The three bridge needs land on three distinct tiers: no Tier A
discharge (clone decider) settles a Tier B or Tier C need, and no
Tier B conditional settles Tier C. -/
theorem bridgeTier_injective : Function.Injective bridgeTier := by
  intro a b hab
  cases a <;> cases b <;> simp_all [bridgeTier]

/-! ## Non-vacuity witness for the Tier B datatype

One concrete `n = 1, h = 1` XOR instance with computed acceptance
count: left circuit accepts exactly on `x = true` (hidden gate
`w = 1, t = 1`; output gate passes the hidden bit through), right
circuit accepts on no input (hidden gate `w = 0, t = 1` never
fires), so the XOR accepts on exactly one of the two assignments.
This witnesses that `acceptCount`/`acceptProb` are computable
predicates on the datatype, not that any external algorithm or
lower bound holds. -/

/-- Left witness circuit: accepts iff the single input is true. -/
def witnessLeft : ThrThr2 1 1 where
  hidden := fun _ => ⟨fun _ => 1, 1⟩
  outW := fun _ => 1
  outT := 1

/-- Right witness circuit: accepts on no input. -/
def witnessRight : ThrThr2 1 1 where
  hidden := fun _ => ⟨fun _ => 0, 1⟩
  outW := fun _ => 1
  outT := 1

def witnessXor : XorThrThr2 1 1 where
  left := witnessLeft
  right := witnessRight

theorem witness_acceptCount : witnessXor.acceptCount = 1 := by
  decide

theorem witness_acceptProb : witnessXor.acceptProb = 1 / 2 := by
  unfold XorThrThr2.acceptProb
  rw [witness_acceptCount]
  norm_num

/-! ## Addendum (loop_frontiertier_02): transcript-sourced items

Provenance for this whole section: USER-SUPPLIED-TRANSCRIPT
(full transcript of Ryan Williams, Paul G. Allen Distinguished
Lecture 2024, "A Dogged Pursuit For Satisfaction", intro by Paul
Beame, incl. Q&A, pasted in-session). NOT independently fetched
in-room; the YouTube page fetch this pass returned page shell
only (see papers/loop_frontiertier_02.md). Nothing below is
quoted as theorem text.

Tier B2 (NEW frontier item, transcript gist, FOCS work previewed
in the talk after the STOC 2026 THR-THR result): depth-2 neural
nets with sine activation (linear combination at least threshold
fires). Win-win gist: either a simple AND-of-ORs-type function
needs exponential-size depth-2 sine-activation networks, or there
is a deterministic CNF-SAT algorithm in 2^(n/2) time (matching
Grover, refuting SETH strongly, per the gist); disjointness
corollary gist: subexponential depth-2 nets for disjointness give
k-SAT in 2^(n/2) as stated in the talk. Sierpinski triangles are
mentioned in the transcript as context for the new work. The
skeleton below binds ONLY the disjunction shape over abstract
Props; the exponential-size shape, the 2^(n/2) runtime shape, and
the disjointness corollary are NOT formalized here and the gist
is NOT a theorem statement.

Tier A counting remark (transcript Q&A gist): "if you manage to
count [satisfying assignments]... getting a counting SAT
algorithm for a class would actually lift to get you a lower
bound for a larger class... counting can buy you more". Maps to
the Tier A boundary already recorded above: the clone decider
is decision SAT only and the #SAT counting variant remains open
upstream (cslib-frontier PR #15860 notes decision only). No
counting field is added to AccThrDeciderHyp.

Method gloss (talk informal, not a definition): a
faster-than-brute-force CircuitSAT algorithm "reveals a weakness
of small circuits... cannot hide a satisfying assignment as well
as a black box can"; white-box access (seeing the whole circuit)
vs black-box access (probing inputs/outputs only, always 2^n
calls). The 2010 ACC story in the talk (failed CNF-SAT algebraic
attempt, next day an ACC lower bound) is narrative context for
the algorithmic method already skeletonized in Tier A/B above.
Williams' stated beliefs in the transcript (Strong ETH false,
ETH unsure, fine-grained hardness from SETH contrapositives)
are speaker beliefs, not theorems, and bind nothing here. -/

/-- TRANSCRIPT-GIST skeleton only: a win-win disjunction over
abstract lower-shape and fast-algorithm Props (Tier B2 sine-net
item). Neither disjunct is formalized or claimed here. -/
structure SineNetWinWinHyp (lowerShape fastShape : Prop) where
  winwin : lowerShape ∨ fastShape

/-- CONDITIONAL derivation from the named gist field only. -/
theorem sineNetWinWin_conditional {lowerShape fastShape : Prop}
    (H : SineNetWinWinHyp lowerShape fastShape) :
    lowerShape ∨ fastShape :=
  H.winwin

/-! ## Addendum (loop_frontiertier_03): Jukna textbook mapping

Source: Jukna, "Boolean Function Complexity: Advances and
Frontiers", version July 14 2011, user-supplied .docx, text
reused from a main-session python zipfile+XML extraction
(48842 paragraphs; .docx/txt NOT committed to this repo).
Verbatim quotes and line refs: papers/loop_frontiertier_03.md.
Jukna text is external textbook exposition; NOTHING in this
section is a theorem proved here, and no field below claims a
Jukna statement as a kernel result. Formulas in the extraction
are partly garbled; only clean prose is quoted in the record.

B4 equivalence skeleton steps, mapped to existing fields
(comments only; BridgeEquivShadow is read-only sister input,
not edited):
1. Simulation step: Jukna sec. 12.7.1, Theorem 12.27 (Yao 1990,
   Beigel-Tarui 1994): ACC0 circuits are efficiently simulated
   by symmetric depth-2 circuits, the symmetric circuit findable
   in time 2^r (Allender-Gore 1994). Skeleton home: no dedicated
   field in this file; the simulation is inside the proof of
   the Tier A decider existence (AccThrDeciderHyp.exists_decider,
   clone SYM-AND compilation) and inside the unnamed method
   content of ThrThrLowerHyp.transfer. A future B4 room may
   bind it as its own named simulation field; not done here.
2. Fast SAT step: Jukna App. A.4.1: ACC0 satisfiability decidable
   in time 2^(n - n^Omega(1)) (formula garbled in extraction;
   prose quoted in record). Skeleton home: AccThrDeciderHyp
   .exists_decider at Tier A (clone exists_accThrSAT_decider
   shape); CappRuntimeShape/CappThrThrHyp.fast at Tier B.
   Sister read-only mirror: BridgeEquivShadow FastSatShadow
   feeding WilliamsSepTransferHyp.transfer.
3. Hierarchy contradiction step: Jukna App. A.4.1: ACC0 containing
   NEXP would give subexponential nondeterministic decisions for
   NEXP languages, contradicting the nondeterministic time
   hierarchy; hence super-polynomial ACC0 size for succinct
   3-SAT. Skeleton home: the named transfer fields only,
   ThrThrLowerHyp.transfer here and AccThrSepTransferHyp /
   WilliamsSepTransferHyp.transfer in BridgeEquivShadow
   (read-only). The hierarchy step itself is not modelled.
4. Target-language step: Jukna's succinct 3-SAT definition
   (sec. 12.7 and App. A.4.1). Skeleton home: none here; the
   clone Tier A separation is stated against NQuasiP/ACC0Thr
   class predicates (loop_frontiertier_01 Tier A), and any
   succinct-3SAT binding belongs to a transfer room.

Tier C note (B3c shape): Jukna Research Problem 12.26 (2011),
"Prove or disprove that Majority in ACC0", predates TC0
frontier terminology (0 hits for "TC0" in the extraction;
threshold material is sec. 11.10 plus symmetric/depth-2
circuits, Ch. 11-12). It neither strengthens nor weakens
Tc0OpenHyp: different class (ACC0 vs TC0), open then, and the
Tier C statement here rests on the Williams slides quote.
Majority for prime-modulus ACC0 is resolved negatively in
Jukna sec. 12.7 / App. A.4.1 explicitness caveat; composite
modulus remains unclear there. Ancestor material only. -/

#print axioms sineNetWinWin_conditional
#print axioms accThr_decider_conditional
#print axioms capp_runtime_conditional
#print axioms capp_accurate_conditional
#print axioms thrthr_lower_conditional
#print axioms thrthr_combined_conditional
#print axioms tc0_open_conditional
#print axioms bridgeTier_injective
#print axioms XorThrThr2.acceptCount_le
#print axioms XorThrThr2.acceptProb_le_one
#print axioms witness_acceptCount
#print axioms witness_acceptProb

end FrontierTierShadow
