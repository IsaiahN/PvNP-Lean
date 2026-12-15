import Mathlib.Tactic
import OwfAcceptSpec
import HillAssemblySpec

/-!
# AcceptMatingSpec - THE ACCEPTANCE LAYER MATED WITH THE ASSEMBLY'S TOYS
(the cryptomania default lane; the mating of OwfAcceptSpec's kill forms with
HillAssemblySpec's toy world, at the toy scale where the counts are exact)

THE ONE QUESTION: CAN OwfAcceptSpec's ACCEPTANCE SPECIFICATION BE MATED WITH
HillAssemblySpec's TOY WORLD AT THE CORRIDOR'S STANDARD - the two specs'
candidate predicates CORRESPONDED where they meet (definitionally, `Iff.rfl`),
each kill form that APPLIES at the toy scale INSTANTIATED (the genuine toy
ADMITTED, the named fakes REFUSED), each kill form that does NOT apply NAMED
AND PRICED (never faked), and the whole mating NON-VACUOUS?

THE TWO-GRADE DEPENDENCY (stated per the two-grade rule): importing the
SIBLING SPECS is an ALLOWLIST-GRADE dependency. HillAssemblySpec consumes
the verified upstream PaperLib closure at [propext, Classical.choice,
Quot.sound] (0 sorryAx) and its statements mention noncomputable PMF/PRF
definitions; this file's statements that mention them inherit that grade,
NAMED, never merged with the corridor's own grade. This file's OWN new
theorems (the correspondences, the kill instances, the refusals, the
admitted-family faces, the capstone) are pure definitional/finite arguments
over `Fin 16` and must stay [propext, Quot.sound] or cleaner.

THE MATING, PRECISELY:

- THE CORRESPONDENCE (Section 0): OwfAccept and HillAssembly independently
  declare the SAME toy vocabulary (`W = Fin 16`, the 8-form inverter language
  `candInv`, the predicate `OneWayToy`, the table `piTable`). Their
  predicates are DEFINITIONALLY equal - the correspondence is `Iff.rfl`,
  and the two tables are literally the same term (`rfl`). This is the
  interface: HillAssembly's toy OWF candidate is OwfAccept's KILL-1 object.

- THE KILLS INSTANTIATED (Sections 1-2): at the toy scale all three kill
  forms type (`W -> W` candidates).
  * KILL-1 (closed-form): the genuine table ADMITTED (from the assembly's
    `oneWay_toy` through the correspondence); the identity REFUSED.
  * KILL-2 (oracle-keyed/backdoor): the affine fake `x |-> 7x + 2` REFUSED
    (it IS keyed affine - the kill's own witness); the table PASSES.
  * KILL-3 (time-budget): the table passes at `t = 12`; and the kill is
    NOT redundant - a candidate that passes KILL-1 and KILL-2 but FAILS
    KILL-3 is exhibited and proved refused, so the budget face carries
    content of its own.

- THE ARITY GAP (Section 3, PRICED): the kill language is stated over
  candidate inverters `Fin 8 -> W -> W` for maps `W -> W`. HillAssembly's
  PRG toy is `W -> W x W` and its PRF toy is `W -> W -> W`: NO kill of the
  layer types at those arities. That is said here and priced (a per-
  coordinate inverter language and keyed-family kills are the extension a
  real mating would need), never faked. What IS proved: the coordinate
  readings of the PRG toy are REFUSED by the layer (its first projection is
  the identity), and the banked PRF toy's every key section is REFUSED
  (constant maps are keyed affine with `a = 0`). A DIFFERENT PRF toy whose
  every section IS admitted is then exhibited - so the mating is not
  vacuous on the keyed side either.

FALSIFIER DISCIPLINE: a kill that fails on the genuine candidate refutes the
layer; a fake that passes all kills is a MISSING KILL. The open-ended rule
carried: each passing fake adds a kill. No P = NP or P != NP claim anywhere.
Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace AcceptMating

/-! ### 0. THE CORRESPONDENCE (the two specs' toy vocabularies, definitionally) -/

/-- The two specs' inverter languages are THE SAME FUNCTION: both are the
8-form list over `Fin 16`, and both definitions elaborate to the same
recursor term. -/
theorem candInv_mate : HillAssembly.candInv = OwfAccept.candInv := rfl

/-- The two specs' one-way toy predicates agree, definitionally: same domain
`Fin 16`, same inverter language, same shape. This is the mating's interface
- a HillAssembly toy candidate read through OwfAccept's KILL-1. -/
theorem oneWayToy_mate (f : Fin 16 → Fin 16) :
    HillAssembly.OneWayToy f ↔ OwfAccept.OneWayToy f := Iff.rfl

/-- The two specs' certified tables are THE SAME TERM. -/
theorem piTable_mate : HillAssembly.piTable = OwfAccept.piTable := rfl

/-- KILL-1 is the predicate itself: the layer's first kill IS the assembly's
toy OWF face. -/
theorem kill1_mate (f : Fin 16 → Fin 16) :
    OwfAccept.Kill1 f ↔ HillAssembly.OneWayToy f := Iff.rfl

/-- **THE MATING FACE, BUNDLED:** the four definitional correspondences
simultaneously - the interface, nothing re-derived. -/
def MatingFace : Prop :=
  (HillAssembly.candInv = OwfAccept.candInv) ∧
  (∀ f : Fin 16 → Fin 16, HillAssembly.OneWayToy f ↔ OwfAccept.OneWayToy f) ∧
  (HillAssembly.piTable = OwfAccept.piTable) ∧
  (∀ f : Fin 16 → Fin 16, OwfAccept.Kill1 f ↔ HillAssembly.OneWayToy f)

/-- The mating face, proved: each clause is `rfl` or `Iff.rfl`. -/
theorem matingFace : MatingFace := ⟨rfl, fun _ => Iff.rfl, rfl, fun _ => Iff.rfl⟩

/-! ### 1. THE KILLS INSTANTIATED ON THE ASSEMBLY'S GENUINE OWF TOY

The genuine candidate is HillAssembly's `piTable`; the kills are OwfAccept's
three admission tests. Each kill that applies is discharged, and the three
together re-establish the admission through the mating (never merely cited). -/

/-- **KILL-1 ON THE GENUINE TOY:** the table escapes every closed-form
inverter - proved from the ASSEMBLY's `oneWay_toy` through the correspondence
(the mating's direction HillAssembly -> OwfAccept). -/
theorem toy_kill1 : OwfAccept.Kill1 OwfAccept.piTable :=
  (oneWayToy_mate _).mp HillAssembly.oneWay_toy

/-- **KILL-2 ON THE GENUINE TOY:** the table is not ANY keyed affine map
(banked in OwfAcceptSpec, cited at its grade). -/
theorem toy_kill2 : OwfAccept.Kill2 OwfAccept.piTable :=
  OwfAccept.piTable_admitted.2.1

/-- **KILL-3 ON THE GENUINE TOY:** every inverter fails on at least 12 of the
window's 16 cells (banked in OwfAcceptSpec, cited at its grade). -/
theorem toy_kill3 : OwfAccept.Kill3 OwfAccept.piTable 12 :=
  OwfAccept.piTable_admitted.2.2

/-- **THE ADMISSION, RE-ESTABLISHED THROUGH THE MATING:** the three kills'
conjunction, each discharged above from the mated side. -/
theorem toy_admitted : OwfAccept.OwfAdmitted OwfAccept.piTable 12 :=
  ⟨toy_kill1, toy_kill2, toy_kill3⟩

/-! ### 2. THE NAMED FAKES REFUSED (banked forms, re-read through the mating) -/

/-- **THE TRIVIAL FAKE, REFUSED BY KILL-1:** the identity is inverted by the
identity inverter everywhere - no escape exists. -/
theorem id_killed : ¬ OwfAccept.Kill1 id := by
  intro h
  obtain ⟨x, hne⟩ := h 0
  simp [OwfAccept.candInv] at hne

theorem id_refused : ¬ OwfAccept.OwfAdmitted id 12 := fun h => id_killed h.1

/-- **THE BACKDOORED FAKE, REFUSED BY KILL-2:** the map `x |-> 7x + 2` IS a
keyed affine composition - the hidden key `(7, 2)` is the kill's own
witness. -/
theorem affine_killed : ¬ OwfAccept.Kill2 (fun x : Fin 16 => 7 * x + 2) := by
  intro h
  obtain ⟨x, hne⟩ := h 7 2
  exact hne rfl

theorem affine_refused : ¬ OwfAccept.OwfAdmitted (fun x : Fin 16 => 7 * x + 2) 12 :=
  fun h => affine_killed h.2.1

/-! ### 3. KILL-3 IS NOT REDUNDANT (a witness passing KILL-1 and KILL-2)

No Kill-3 fake is banked in OwfAcceptSpec; one is exhibited here. The
windowed map agrees with the identity on the low half of the window, so the
identity inverter succeeds there - the budget face fails - while the map
still escapes the closed-form language and is not affine. -/

/-- The windowed candidate: identity on `x < 8`, doubling above. -/
def windowed : Fin 16 → Fin 16 := fun x => if (x : Nat) < 8 then x else 2 * x

theorem windowed_kill1 : OwfAccept.Kill1 windowed := by decide

theorem windowed_kill2 : OwfAccept.Kill2 windowed := by decide

/-- The identity inverter succeeds on the window's low half - the budget face
fails at `t = 12` (at least 8 cells are inverted, not fewer than 12). -/
theorem windowed_not_kill3 : ¬ OwfAccept.Kill3 windowed 12 := by decide

/-- **KILL-3 CARRIES CONTENT:** a candidate passing KILL-1 and KILL-2 is still
REFUSED by KILL-3 - the three kills are not redundant as a set. -/
theorem kills_not_redundant :
    OwfAccept.Kill1 windowed ∧ OwfAccept.Kill2 windowed ∧
      ¬ OwfAccept.OwfAdmitted windowed 12 :=
  ⟨windowed_kill1, windowed_kill2, fun h => windowed_not_kill3 h.2.2⟩

/-! ### 4. THE ARITY GAP (the kills that do NOT apply - said and priced)

OwfAccept's kill language is `Fin 8 -> W -> W` inverters against candidates
`W -> W`. HillAssembly's PRG toy has type `W -> W x W` and its PRF toy
`W -> W -> W`: no kill types at those arities (see the `#check`s in the audit).
What the layer CAN say about them is proved below: their naive readings are
refused. Extending the layer (per-coordinate inverters for PRG candidates,
keyed-family kills for PRF candidates) is the priced next step - never faked
as an admission. -/

/-- The PRG toy's first projection is the identity, so the layer refuses it. -/
theorem prg_fst_refused : ¬ OwfAccept.OwfAdmitted (fun x : Fin 16 => (x, x + 3).1) 12 :=
  id_refused

/-- **THE BANKED PRF TOY'S SECTIONS ARE REFUSED:** every key section of
`fun k _ => k` is a constant map - keyed affine with `a = 0` - killed by
KILL-2. The PRF toy's separation face is a different object from the OWF
admission. -/
theorem const_killed (k : Fin 16) : ¬ OwfAccept.Kill2 (fun _ : Fin 16 => k) := by
  intro h
  obtain ⟨x, hne⟩ := h 0 k
  exact hne (by simp)

theorem prf_toy_sections_refused (k : Fin 16) :
    ¬ OwfAccept.OwfAdmitted (fun _ : Fin 16 => k) 12 :=
  fun h => const_killed k h.2.1

/-- **AN ADMITTED PRF TOY:** the family `k |-> (x |-> if x = 0 then k + 1 else k)`
- every section passes the acceptance layer at `t = 12`. -/
def prfToyAdmitted : Fin 16 → Fin 16 → Fin 16 :=
  fun k x => if x = 0 then k + 1 else k

theorem prfToyAdmitted_sections :
    ∀ k : Fin 16, OwfAccept.OwfAdmitted (prfToyAdmitted k) 12 := by decide

/-- The admitted family IS a toy PRF by the assembly's separation predicate
(distinct keys differ at `x = 0`). -/
theorem prfToyAdmitted_separates : HillAssembly.PRFToy prfToyAdmitted := by
  unfold HillAssembly.PRFToy prfToyAdmitted
  decide

/-! ### 5. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE ARITY GAP: the kill language covers `W -> W` candidates only. The
    PRG toy (`W -> W x W`) and the banked PRF toy (`W -> W -> W`) are outside
    it; the extension (per-coordinate inverters, keyed-family kills) is
    priced, not built. The refusals above are the layer's verdict on their
    naive readings, not on the toys themselves.
(b) THE REAL ADVERSARY: every poly-time machine - the toy's 8 closed forms
    UNDER-represent it; the kernel-checked real form is upstream
    (`PaperLib.Computability.IsAverageCaseOneWay`).
(c) THE REAL BACKDOOR CLASS and THE REAL BUDGET BAND: the key-recovery
    adversaries beyond affine forms; the negligible fraction over the
    standard ensemble. The toy's affine family and `t` of 16 are the
    shapes' stand-ins.
(d) THE TWO GRADES: this file imports the sibling specs, an
    ALLOWLIST-GRADE dependency. Statements mentioning HillAssembly's
    noncomputable PMF/PRF vocabulary inherit [propext, Classical.choice,
    Quot.sound] at the upstream grade; the local finite theorems stay below
    the allowlist. Never merged.
(e) THE OPEN-ENDED RULE: the specification is complete exactly as far as the
    fake forms are named - a fake passing all kills adds a kill. The layer
    ADMITS, it does not BUILD.
No theorem here claims P = NP, P != NP, or that any one-way function, PRG or
PRF exists. The filters remain filters. Circle.
-/

/-! ### 6. THE CAPSTONE: THE MATING IS NON-VACUOUS -/

/-- **THE MATING'S CAPSTONE:** the assembly's genuine OWF toy is ADMITTED under
the acceptance layer, the PRG toy is certified by the assembly's own PRG
predicate, the admitted PRF toy separates, and EVERY section of it is admitted
by the layer. This certifies the MATING (the two specs' objects meet, the
kills adjudicate, the verdicts travel), never any real-world candidate. -/
def AcceptMatingSound : Prop :=
  OwfAccept.OwfAdmitted OwfAccept.piTable 12 ∧
  HillAssembly.PRGToy (fun x => (x, x + 3)) (2, 2) ∧
  HillAssembly.PRFToy prfToyAdmitted ∧
  (∀ k : Fin 16, OwfAccept.OwfAdmitted (prfToyAdmitted k) 12)

/-- The capstone, proved by the mated faces. -/
theorem acceptMating_sound_toy : AcceptMatingSound :=
  ⟨toy_admitted, HillAssembly.prg_toy, prfToyAdmitted_separates,
    prfToyAdmitted_sections⟩

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the correspondences are definitional and the kill instances
finite - the corridor's own theorems should be [propext, Quot.sound] or
cleaner; 0 sorryAx; 0 Classical.choice. The theorems that cite the sibling
specs' banked faces inherit their grade (named, never merged). The record
banks whatever the audit returns, per theorem, with any delta named. -/

#print axioms candInv_mate
#print axioms oneWayToy_mate
#print axioms piTable_mate
#print axioms kill1_mate
#print axioms matingFace
#print axioms toy_kill1
#print axioms toy_kill2
#print axioms toy_kill3
#print axioms toy_admitted
#print axioms id_killed
#print axioms id_refused
#print axioms affine_killed
#print axioms affine_refused
#print axioms windowed_kill1
#print axioms windowed_kill2
#print axioms windowed_not_kill3
#print axioms kills_not_redundant
#print axioms prg_fst_refused
#print axioms const_killed
#print axioms prf_toy_sections_refused
#print axioms prfToyAdmitted_sections
#print axioms prfToyAdmitted_separates
#print axioms acceptMating_sound_toy

#check @OwfAccept.Kill1
#check @OwfAccept.Kill2
#check @OwfAccept.Kill3
#check @HillAssembly.PRGToy
#check @HillAssembly.PRFToy
#check @AcceptMatingSound
#check @MatingFace

end AcceptMating
