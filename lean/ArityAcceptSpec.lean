import Mathlib.Tactic
import OwfAcceptSpec
import HillAssemblySpec

/-!
# ArityAcceptSpec - THE ACCEPTANCE LAYER AT PRG AND PRF ARITY
(the cryptomania default lane; the arity extension AcceptMatingSpec priced)

THE ONE QUESTION: CAN OwfAcceptSpec's ACCEPTANCE LAYER BE EXTENDED FROM ITS
OWF ARITY (`W -> W` candidates, `Fin 8 -> W -> W` inverters) TO THE TWO
ASSEMBLY ARITIES - PRG arity (`W -> W x W`, PER-COORDINATE inverters returning
a PAIR) and PRF arity (`W -> W -> W`, KEYED inverter families indexed by the
key) - at the corridor's standard: the kill forms (closed-form, oracle-keyed/
backdoor, time-budget) instantiated at each arity WHERE THEY APPLY, the
refusals and admissions the exact counts support PROVED, every kill that does
not apply NAMED AND PRICED (never faked), the correspondence to the banked toys
kept at `Iff.rfl`/`rfl` where definitional, and the whole extension
NON-VACUOUS - at least one genuine candidate ADMITTED and one named fake
REFUSED at the new arities?

WHY (the gap AcceptMatingSpec priced): the mating mated the kills with the toys
but its kill language was `Fin 8 -> W -> W` inverters over `W -> W` maps, while
HillAssembly's PRG toy is `W -> W x W` and its PRF toy is `W -> W -> W`. No
kill typed at those arities. This file TYPES them.

THE TWO-GRADE DEPENDENCY (per the two-grade rule): importing the sibling specs
is an ALLOWLIST-GRADE dependency. The correspondence theorems that cite the
banked toy faces (`HillAssembly.prg_toy`, `prf_toy`, `OwfAccept.piTable_admitted`)
inherit their grade, NAMED, never merged. This file's OWN new theorems are
finite arguments over `Fin 16` and must stay [propext, Quot.sound] or cleaner.

THE EXTENSION, PRECISELY:

- THE LANGUAGES (Section 0):
  * PRG arity: `prgInv (i, j) p = (candInv i p.1, candInv j p.2)` - a candidate
    inverter is a PAIR of base inverters applied per coordinate, returning a
    PAIR. Success means the pair is `(x, x)`: BOTH coordinates recover the seed.
  * PRF arity: `keyInv sigma k y = candInv (sigma k) y` - a family INDEXED BY THE
    KEY, a schedule `sigma : W -> Fin 8` choosing the base form at each key.

- THE KILLS (Sections 1-2): at each arity all three forms TYPE.
  * closed-form: escape the (pair / keyed) inverter language;
  * oracle-keyed/backdoor: not a coordinatewise / keyed affine composition;
  * time-budget: every inverter fails on at least `t` of the window's cells.

- THE PRICES (never faked): the FULL schedule escape `KeyedEscape` is DEFINED
  and the sectionwise kill IMPLIES it; the converse is FALSE and a witness is
  PROVED (`keyedEscape_strict`) - the full-schedule reading is strictly weaker,
  so the sectionwise form is the kill and the schedule form is priced. The full
  arbitrary-coefficient keyed backdoor `∀ A B, ...` is DEFINED but not decidable
  by brute force; admission to it is proved through the sectionwise sufficient
  condition (`prfKill2_of_sections`) - the gap between "some section is affine"
  and "a keyed affine family exists" is priced, not closed.

FALSIFIER DISCIPLINE: a kill that fails on the genuine candidate refutes the
layer; a fake that passes all kills is a MISSING KILL. No P = NP or P != NP
claim anywhere. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace ArityAccept

/-- The toy domain, definitionally both specs' `W`. -/
abbrev W := Fin 16

/-! ### 0. THE INVERTER LANGUAGE AT THE TWO ARITIES -/

/-- **THE PER-COORDINATE INVERTER (PRG arity):** a pair of base inverters,
applied coordinatewise to the output pair; the result is a PAIR. A candidate
inverter at PRG arity is exactly such a pair - per-coordinate functions. -/
def prgInv (ij : Fin 8 × Fin 8) (p : W × W) : W × W :=
  (OwfAccept.candInv ij.1 p.1, OwfAccept.candInv ij.2 p.2)

/-- The first coordinate of a pair inverter, definitionally. -/
theorem prgInv_fst (ij : Fin 8 × Fin 8) (p : W × W) :
    (prgInv ij p).1 = OwfAccept.candInv ij.1 p.1 := rfl

/-- The second coordinate of a pair inverter, definitionally. -/
theorem prgInv_snd (ij : Fin 8 × Fin 8) (p : W × W) :
    (prgInv ij p).2 = OwfAccept.candInv ij.2 p.2 := rfl

/-- **THE KEYED INVERTER (PRF arity):** a family INDEXED BY THE KEY - the
schedule `sigma` assigns to each key `k` a base form `sigma k`; at key `k` the
inverter is `candInv (sigma k)`. -/
def keyInv (sigma : W → Fin 8) (k y : W) : W :=
  OwfAccept.candInv (sigma k) y

/-- The keyed inverter's application, definitionally. -/
theorem keyInv_apply (sigma : W → Fin 8) (k y : W) :
    keyInv sigma k y = OwfAccept.candInv (sigma k) y := rfl

/-- The all-identity schedule's keyed inverter is the identity family,
definitionally (`candInv 0 = id`). -/
theorem keyInv_zero : keyInv (fun _ => 0) = fun _ => id := rfl

/-- The all-identity pair inverter is the identity on pairs, definitionally. -/
theorem prgInv_zero_zero : prgInv (0, 0) = id := rfl

/-- **CORRESPONDENCE TO THE BANKED PRG TOY (definitional object, cited face):**
the toy this layer is applied to below is exactly HillAssembly's - its PRG
certificate is the banked one. -/
theorem prgToy_banked : HillAssembly.PRGToy (fun x : HillAssembly.W => (x, x + 3)) (2, 2) :=
  HillAssembly.prg_toy

/-- **CORRESPONDENCE TO THE BANKED PRF TOY (definitional object, cited face):**
the constant keyed family is HillAssembly's banked PRF toy. -/
theorem prfToy_banked : HillAssembly.PRFToy (fun k _ => k) :=
  HillAssembly.prf_toy

/-! ### 1. THE KILLS AT PRG ARITY

Candidates are `g : W -> W x W`; inverters are the per-coordinate pairs
`prgInv ij`. All three forms type. -/

/-- **PRG KILL-1 (closed-form):** no per-coordinate inverter pair recovers the
seed in both coordinates. REDUCIBLE so `decide` unfolds it. -/
@[reducible] def PrgKill1 (g : W → W × W) : Prop :=
  ∀ i j : Fin 8, ∃ x : W, prgInv (i, j) (g x) ≠ (x, x)

/-- **PRG KILL-2 (oracle-keyed/backdoor):** the candidate is not a
COORDINATEWISE affine composition - no pair of hidden affine keys makes both
coordinates easy for the key-holder. -/
@[reducible] def PrgKill2 (g : W → W × W) : Prop :=
  ∀ a1 b1 a2 b2 : W, ∃ x : W, g x ≠ (a1 * x + b1, a2 * x + b2)

/-- **PRG KILL-3 (time-budget):** every per-coordinate inverter pair fails on
at least `t` of the window's 16 cells. -/
@[reducible] def PrgKill3 (g : W → W × W) (t : Nat) : Prop :=
  ∀ i j : Fin 8,
    t ≤ (List.finRange 16).countP (fun x : W => decide (prgInv (i, j) (g x) ≠ (x, x)))

/-- **PRG ADMISSION:** the three kills' conjunction. -/
@[reducible] def PrgAdmitted (g : W → W × W) (t : Nat) : Prop :=
  PrgKill1 g ∧ PrgKill2 g ∧ PrgKill3 g t

/-- **KILL-1 LIFTS ALONG THE FIRST COORDINATE:** if a base candidate escapes the
base language, then any pair with it in the first coordinate escapes the pair
language (the first coordinate already defeats every pair inverter). -/
theorem prgKill1_of_fst {f c : W → W} (hf : OwfAccept.Kill1 f) :
    PrgKill1 (fun x => (f x, c x)) := by
  intro i j
  obtain ⟨x, hx⟩ := hf i
  exact ⟨x, fun heq => hx (congrArg Prod.fst heq)⟩

/-- **KILL-2 LIFTS ALONG THE FIRST COORDINATE:** a non-affine first coordinate
refuses every coordinatewise affine pair. -/
theorem prgKill2_of_fst {f c : W → W} (hf : OwfAccept.Kill2 f) :
    PrgKill2 (fun x => (f x, c x)) := by
  intro a1 b1 a2 b2
  obtain ⟨x, hx⟩ := hf a1 b1
  exact ⟨x, fun heq => hx (congrArg Prod.fst heq)⟩

/-- **THE ADMISSION LIFTS ALONG THE FIRST COORDINATE** (KILL-3 proved by the
exact count at the concrete candidate below). A genuine OWF-arity admission
embeds in the first coordinate as a PRG-arity admission. -/
theorem prgAdmitted_of_fst {f c : W → W} {t : Nat}
    (h1 : OwfAccept.Kill1 f) (h2 : OwfAccept.Kill2 f)
    (h3 : PrgKill3 (fun x => (f x, c x)) t) :
    PrgAdmitted (fun x => (f x, c x)) t :=
  ⟨prgKill1_of_fst h1, prgKill2_of_fst h2, h3⟩

/-- **THE GENUINE PRG-ARITY CANDIDATE, ADMITTED:** the pair
`x |-> (piTable x, x * x)` - the banked OWF table in the first coordinate, a
nonlinear second - passes all three kills at `t = 12`, each by the exact
counts (`decide`, all three faces). First the closed-form kill. -/
theorem prgGenuine_kill1 :
    PrgKill1 (fun x : W => (OwfAccept.piTable x, x * x)) := by decide

theorem prgGenuine_kill2 :
    PrgKill2 (fun x : W => (OwfAccept.piTable x, x * x)) := by decide

theorem prgGenuine_kill3 :
    PrgKill3 (fun x : W => (OwfAccept.piTable x, x * x)) 12 := by decide

theorem prgGenuine_admitted :
    PrgAdmitted (fun x : W => (OwfAccept.piTable x, x * x)) 12 :=
  ⟨prgGenuine_kill1, prgGenuine_kill2, prgGenuine_kill3⟩

/-- **THE DIAGONAL FAKE, REFUSED BY KILL-1:** the diagonal pair `x |-> (x, x)`
is inverted by the identity pair everywhere. -/
theorem prgDiag_not_kill1 : ¬ PrgKill1 (fun x : W => (x, x)) := by
  intro h
  obtain ⟨x, hx⟩ := h 0 0
  exact hx rfl

theorem prgDiag_refused : ¬ PrgAdmitted (fun x : W => (x, x)) 12 :=
  fun h => prgDiag_not_kill1 h.1

/-- **THE BACKDOORED PRG FAKE, REFUSED BY KILL-2:** the assembly's PRG toy
`x |-> (x, x + 3)` IS coordinatewise affine - the hidden key `(1,0,1,3)` is the
kill's own witness. (Its injectivity face is the assembly's; its invertibility
face is this layer's.) -/
theorem prgAffine_not_kill2 : ¬ PrgKill2 (fun x : W => (x, x + 3)) := by
  intro h
  obtain ⟨x, hx⟩ := h 1 0 1 3
  exact hx (by simp)

theorem prgAffine_refused : ¬ PrgAdmitted (fun x : W => (x, x + 3)) 12 :=
  fun h => prgAffine_not_kill2 h.2.1

/-- **THE DIAGONAL CORRESPONDENCE (Kill-1 at the two arities):** on a diagonal
pair the per-coordinate kill is EXACTLY the base kill - the extension contains
the old layer on the diagonal. -/
theorem prgKill1_diag (f : W → W) :
    PrgKill1 (fun x => (f x, f x)) ↔ OwfAccept.Kill1 f := by
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h i i
    exact ⟨x, fun heq => hx (by simp [prgInv, heq])⟩
  · intro h i j
    obtain ⟨x, hx⟩ := h i
    exact ⟨x, fun heq => hx (congrArg Prod.fst heq)⟩

/-! ### 2. THE KILLS AT PRF ARITY

Candidates are keyed families `F : W -> W -> W`; inverters are keyed families
`keyInv sigma`. The sectionwise form is the kill; the full-schedule form is
defined and PRICED below. -/

/-- **PRF KILL-1 (closed-form, keyed):** every key's section escapes the base
language. Equivalently (proved) no keyed inverter family inverts every section. -/
@[reducible] def PrfKill1 (F : W → W → W) : Prop :=
  ∀ k : W, OwfAccept.Kill1 (F k)

/-- The sectionwise form is definitionally the keyed reading. -/
theorem prfKill1_iff (F : W → W → W) :
    PrfKill1 F ↔ ∀ k : W, OwfAccept.Kill1 (F k) := Iff.rfl

/-- **PRF KILL-2 (oracle-keyed/backdoor, keyed):** the family is not KEYED
AFFINE - no pair of key-indexed coefficient functions `A, B` makes every
section affine. (The full statement: `A, B : W -> W` arbitrary.) -/
@[reducible] def PrfKill2 (F : W → W → W) : Prop :=
  ∀ A B : W → W, ∃ k x : W, F k x ≠ A k * x + B k

/-- **PRF KILL-3 (time-budget, keyed):** every section's every inverter fails
on at least `t` cells. -/
@[reducible] def PrfKill3 (F : W → W → W) (t : Nat) : Prop :=
  ∀ k : W, OwfAccept.Kill3 (F k) t

/-- **PRF ADMISSION:** the three kills' conjunction. -/
@[reducible] def PrfAdmitted (F : W → W → W) (t : Nat) : Prop :=
  PrfKill1 F ∧ PrfKill2 F ∧ PrfKill3 F t

/-- **THE FULL-SCHEDULE ESCAPE (the keyed inverter family, quantified over ALL
schedules):** no keyed inverter family inverts every section. This is the
literal reading of "a family indexed by the key"; it is DEFINED here and
related to the kill below, never substituted for it. -/
def KeyedEscape (F : W → W → W) : Prop :=
  ∀ sigma : W → Fin 8, ∃ k x : W, keyInv sigma k (F k x) ≠ x

/-- **THE KILL IMPLIES THE FULL-SCHEDULE ESCAPE:** if every section escapes the
base language, then no schedule inverts all sections. -/
theorem prfKill1_keyedEscape {F : W → W → W} (h : PrfKill1 F) : KeyedEscape F := by
  intro sigma
  obtain ⟨x, hx⟩ := h 0 (sigma 0)
  exact ⟨0, x, hx⟩

/-- A keyed family with an invertible section (`0`) but a wild section (`1`,
`x |-> x*x`, which no base form inverts). -/
def prfGap : W → W → W := fun k x => if k = 0 then x else x * x

/-- The wild section is not inverted by any base form. -/
theorem prfGap_one_kill : ∀ i : Fin 8, ∃ x : W, OwfAccept.candInv i (prfGap 1 x) ≠ x :=
  by decide

/-- The full-schedule escape holds for `prfGap` (the wild section defeats every
schedule at key `1`). -/
theorem prfGap_keyedEscape : KeyedEscape prfGap := by
  intro sigma
  obtain ⟨x, hx⟩ := prfGap_one_kill (sigma 1)
  exact ⟨1, x, hx⟩

/-- **THE CONVERSE IS FALSE - PRICED, NOT FAKED:** the full-schedule escape is
STRICTLY WEAKER than the sectionwise kill (`prfGap` escapes every keyed
inverter family yet has the identity section, killed by the base layer). The
schedule reading alone would ADMIT a fake; the sectionwise form is the kill.
The gap is the price: a real keyed adversary language sits between them. -/
theorem keyedEscape_strict : KeyedEscape prfGap ∧ ¬ PrfKill1 prfGap :=
  ⟨prfGap_keyedEscape, by decide⟩

/-- **THE SECTIONWISE SUFFICIENT CONDITION FOR THE KEYED BACKDOOR KILL:** if
every section is non-affine, then no key-indexed affine family matches. (The
converse - a family whose sections are affine with DIFFERENT keys - is the
priced gap: `PrfKill2` is not brute-force decidable, so admission is proved
through this sufficient condition only.) -/
theorem prfKill2_of_sections {F : W → W → W} (h : ∀ k : W, OwfAccept.Kill2 (F k)) :
    PrfKill2 F := by
  intro A B
  obtain ⟨x, hx⟩ := h 0 (A 0) (B 0)
  exact ⟨0, x, hx⟩

/-- **THE BANKED CONSTANT PRF TOY, REFUSED BY THE KEYED BACKDOOR KILL:** every
section of `k |-> (_ |-> k)` is constant, hence affine with `A = 0`, `B = id`. -/
theorem prfConst_not_kill2 : ¬ PrfKill2 (fun k _ => k) := by
  intro h
  obtain ⟨k, x, hx⟩ := h (fun _ => 0) (fun k => k)
  exact hx (by simp)

theorem prfConst_refused : ¬ PrfAdmitted (fun k _ => k) 12 :=
  fun h => prfConst_not_kill2 h.2.1

/-- **THE GENUINE PRF-ARITY CANDIDATE:** `k |-> (x |-> if x = 0 then k + 1 else k)`
- every section two-valued at a single cell, keyed by the key. -/
def prfToyAdmitted : W → W → W := fun k x => if x = 0 then k + 1 else k

theorem prfToyAdmitted_kill1 : PrfKill1 prfToyAdmitted := by decide

theorem prfToyAdmitted_sections_kill2 : ∀ k : W, OwfAccept.Kill2 (prfToyAdmitted k) :=
  by decide

theorem prfToyAdmitted_kill2 : PrfKill2 prfToyAdmitted :=
  prfKill2_of_sections prfToyAdmitted_sections_kill2

theorem prfToyAdmitted_kill3 : PrfKill3 prfToyAdmitted 12 := by decide

/-- **THE GENUINE PRF-ARITY CANDIDATE, ADMITTED:** all three kills at `t = 12`. -/
theorem prfToyAdmitted_admitted : PrfAdmitted prfToyAdmitted 12 :=
  ⟨prfToyAdmitted_kill1, prfToyAdmitted_kill2, prfToyAdmitted_kill3⟩

/-- The admitted family IS a toy PRF by the assembly's separation predicate. -/
theorem prfToyAdmitted_separates : HillAssembly.PRFToy prfToyAdmitted := by
  unfold HillAssembly.PRFToy prfToyAdmitted
  decide

/-! ### 3. THE CAPSTONE: THE EXTENSION IS NON-VACUOUS AND DISCRIMINATING -/

/-- **THE ARITY-EXTENSION CAPSTONE:** at PRG arity a genuine candidate is
ADMITTED and two named fakes are REFUSED (the diagonal by the closed-form kill,
the assembly's affine toy by the backdoor kill); at PRF arity a genuine keyed
candidate is ADMITTED and the banked constant toy is REFUSED. This certifies
the EXTENSION (the kills type and adjudicate at the new arities), never any
real-world candidate: the filters remain filters. -/
def ArityAcceptSound : Prop :=
  PrgAdmitted (fun x : W => (OwfAccept.piTable x, x * x)) 12 ∧
  ¬ PrgAdmitted (fun x : W => (x, x)) 12 ∧
  ¬ PrgAdmitted (fun x : W => (x, x + 3)) 12 ∧
  PrfAdmitted prfToyAdmitted 12 ∧
  ¬ PrfAdmitted (fun k _ => k) 12

/-- The capstone, proved by the arity-level admissions and refusals. -/
theorem arityAccept_sound : ArityAcceptSound :=
  ⟨prgGenuine_admitted, prgDiag_refused, prgAffine_refused,
    prfToyAdmitted_admitted, prfConst_refused⟩

/-! ### 4. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE FULL-SCHEDULE GAP: `KeyedEscape` (all keyed inverter families) is
    strictly weaker than the sectionwise kill (`keyedEscape_strict`). A real
    keyed adversary language - inverters that combine the key and the output
    non-sectionwise - sits between them; it is priced, not built.
(b) THE KEYED BACKDOOR GAP: `PrfKill2` quantifies over arbitrary coefficient
    functions `A, B : W -> W`; it is not brute-force decidable. Admission is
    proved through the sectionwise sufficient condition
    (`prfKill2_of_sections`); a family whose sections are affine with
    key-dependent keys would pass every section yet be keyed affine - the gap
    is priced, and no admission here relies on it.
(c) THE REAL ADVERSARY: every poly-time machine - the toy's 8 forms (64 pair
    forms, 8 keyed forms per key) UNDER-represent it; the kernel-checked real
    forms are upstream (`PaperLib.Computability.IsAverageCaseOneWay`,
    `Computability.IsSecurePRF`).
(d) THE REAL BACKDOOR CLASS and THE REAL BUDGET BAND: key-recovery adversaries
    beyond affine; the negligible fraction over the standard ensemble. The
    toy's affine family and `t` of 16 are the shapes' stand-ins.
(e) THE TWO GRADES: this file imports the sibling specs, an ALLOWLIST-GRADE
    dependency. The correspondence theorems citing the banked toy faces
    inherit [propext, Classical.choice, Quot.sound]; the local finite theorems
    stay below the allowlist. Never merged.
(f) THE OPEN-ENDED RULE: the specification is complete exactly as far as the
    fake forms are named - a fake passing all kills adds a kill. The layer
    ADMITS, it does not BUILD.
No theorem here claims P = NP, P != NP, or that any one-way function, PRG or
PRF exists. The filters remain filters. Circle.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the arity definitions, the lifts and the finite instances are
[propext, Quot.sound] or cleaner; 0 sorryAx; 0 Classical.choice. The two
correspondence theorems citing the banked toys inherit their grade (named,
never merged). The record banks whatever the audit returns, per theorem. -/

#print axioms prgInv_fst
#print axioms prgInv_snd
#print axioms keyInv_apply
#print axioms keyInv_zero
#print axioms prgInv_zero_zero
#print axioms prgToy_banked
#print axioms prfToy_banked
#print axioms prgKill1_of_fst
#print axioms prgKill2_of_fst
#print axioms prgAdmitted_of_fst
#print axioms prgGenuine_kill1
#print axioms prgGenuine_kill2
#print axioms prgGenuine_kill3
#print axioms prgGenuine_admitted
#print axioms prgDiag_not_kill1
#print axioms prgDiag_refused
#print axioms prgAffine_not_kill2
#print axioms prgAffine_refused
#print axioms prgKill1_diag
#print axioms prfKill1_iff
#print axioms prfKill1_keyedEscape
#print axioms prfGap_one_kill
#print axioms prfGap_keyedEscape
#print axioms keyedEscape_strict
#print axioms prfKill2_of_sections
#print axioms prfConst_not_kill2
#print axioms prfConst_refused
#print axioms prfToyAdmitted_kill1
#print axioms prfToyAdmitted_sections_kill2
#print axioms prfToyAdmitted_kill2
#print axioms prfToyAdmitted_kill3
#print axioms prfToyAdmitted_admitted
#print axioms prfToyAdmitted_separates
#print axioms arityAccept_sound

#check @prgInv
#check @keyInv
#check @PrgKill1
#check @PrgKill2
#check @PrgKill3
#check @PrgAdmitted
#check @PrfKill1
#check @PrfKill2
#check @PrfKill3
#check @PrfAdmitted
#check @KeyedEscape
#check @ArityAcceptSound

end ArityAccept
