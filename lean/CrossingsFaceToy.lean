import Mathlib.Tactic

/-!
# CrossingsFaceToy — ROOM GM-3 rows 7-9 crossings at correspondence-face grade

ONE BUILD (registration ROOM GM-3): BridgeSpec-pattern correspondence faces
for the three stated crossings of `CryptoChainSpec.lean` (Run 1390):

- **HILL (OWF => PRG)**, `CryptoChainSpec.lean:110-116`, priced gap `:239-242`:
  the hardcore-predicate machinery / stretch construction.
- **GGM (PRG => PRF)**, `CryptoChainSpec.lean:118-122`, priced gap `:243-244`:
  the tree construction (rec stretching, hybrid argument over the leaves).
- **PKC-ENTRY (PKE => OWF)**, `CryptoChainSpec.lean:124-129`, priced gap
  `:245-248`: the encryption map shown one-way under the scheme's security
  premise, with the PUBLIC/SECRET SPLIT.

GRADE (mandatory strain, repeated at every face): a face proved with its
price as an explicit named hypothesis is NOT the crossing proved. The three
faces below are kernel-checked implications over corridor toy predicates
(`Fin 16`, the 8 closed-form candidate inverters, reproduced in shape from
`CryptoChainSpec.lean:72-198` — reproduced, not imported, so a plain
`lake env lean` recompiles this file, the GK-2/GJ-2 discipline). Every
premise stays in the SPEC-GRADE-HYPOTHESIS family: no OWF, PRG, PRF, or PKE
object at any other grade is exhibited, no upstream crossing is imported or
proved, and the two grades are never merged. No P=NP / P!=NP claim; route
ceiling intact; the kernel is the arbiter.

IMPORT DECISION (exact imports: `Mathlib.Tactic` only): no upstream
ZeroKnowledge import is used, because no face here genuinely uses the actual
`GenerableZeroKnowledge`/`AuxiliaryInputZeroKnowledge` definitions — the
registered closure is faces over corridor predicates, and the ZK module is a
different closure (GK-2, Run 1759) that supplies none of the three crossings.
The upstream HILL/GGM consumption bodies (`HillAssemblySpec.lean`,
`GgmTreeSpec.lean`, `ToyHillSpec.lean`, over the pinned PaperLib closure) are
banked distinct closures, cited in the room paper and NOT re-run here (G3).
Importing them would re-run a banked closure, not build this one.

## THE THREE FACES (premises named; price carried as hypothesis)

1. **HILL face** (`hill_face`): premises `OneWayToyF f` and `HillPrice f`
   (a stretch `g` tied to `f` by `(g x).1 = f x`, injective, with a marked
   point outside its range — the hardcore/stretch machinery as data);
   conclusion `PRGExistsF`. Strain: the toy PRG predicate is the
   `CryptoChainSpec` stand-in (injective + missed point), which carries no
   distinguisher clause, so the one-way premise `hf` does no proof work in
   the face term (kernel-visible: the proof projects the price data). The
   price is where the real HILL content lives; it is hypothesized, never
   proved in general. A concrete price instance for `piTableF` IS exhibited
   (`hill_price_piTable`), so the face instance is non-vacuous at toy grade.
2. **GGM face** (`ggm_face`): premises `PRGToyF G outside` for a named
   stretch `G` and `GgmPriceFor G` (tree-step injectivity + the hybrid-step
   separation clause `GgmStep G`); conclusion `PRFToyF (ggmF G)`, where
   `ggmF` is the depth-4 tree family built from `G` by `ggmGo` recursion on
   the input's bits. The separation is proved by induction on depth from the
   step clause (`ggmGo_separates`) — the toy shadow of the hybrid walk. The
   step clause is itself discharged from stretch injectivity at toy grade
   (`ggmStep_of_injective`), giving the existence form `ggm_face_exists`.
   Strain: the missed-point clause of `PRGToyF` does no work; toy separation
   (`PRFToyF`) is not computational indistinguishability, and no advantage
   sum / hybrid bound at the real grade is proved or hypothesized in
   usable form — that telescoping is the named real price (:243-244).
3. **PKC-entry face** (`pkc_face`): premises the split-correctness data
   `PkcSplitCorrect Enc Dec pk sk` (a matched pair `pk ≠ sk` with
   `Dec sk (Enc pk m) = m`) and the security premise `PkcSecurity Enc pk`
   (the encryption map at the public key escapes every candidate inverter);
   conclusion `OWFExistsF` with witness `Enc pk`. Strain: the conclusion is
   the security premise read at its witness, definitionally; correctness and
   split are exhibited for a concrete split scheme (`pkc_split_toy`,
   `pkc_security_toy`) but do no proof work in the face term. The face's
   correctness form (matched pair) differs from `CryptoChainSpec`'s
   same-key toy `PKCToy` (`:192-193`, reproduced as `PKCToyF` background);
   the diff is the public/secret split the stated crossing prices
   (`:245-248`). Real security (PPT adversary without the secret key,
   negligible success) is the hypothesis, never discharged at any other
   grade.

## TOY INHABITATION (decide / explicit proof, never an upgrade)

`oneWay_toyF` (`piTableF`, witness `x = 0` against all eight forms),
`prg_toyF` (`fun x => (x, x + 3)`, `(2, 2)` outside), `prf_toyF` (constant
family), `pkc_toyF` (same-key pad) reproduce the four `CryptoChainSpec`
toy instances in shape (Run 1390, GL-1 row 6). They inhabit the predicates
at toy grade only; no premise grade is upgraded by them.

## NAMED GAPS (never claimed)

- No real crossing is proved: HILL's hardcore/leftover-length iteration,
  GGM's hybrid advantage bound, and PKC's PPT-security definition are all
  inside the price hypotheses or the toy predicates' missing clauses.
- No upstream definition is used or matched in this file.
- No scalarization: no bits/actions price is computed or summed; predicates
  are kept per object.
- No P=NP / P!=NP claim. Route ceiling intact.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace CrossingsFaceToy

/-! ### 0. Corridor toy vocabulary, reproduced in shape from
`CryptoChainSpec.lean` (Run 1390): `W`/`candInv`/`OneWayToy` (:72-95),
`piTable`/`oneWay_toy` (:137-146), `PRGToy`/`prg_toy` (:155-169),
`PRFToy`/`prf_toy` (:175-183), `PKCToy`/`pkc_toy` (:192-198). -/

abbrev W := Fin 16

/-- The candidate-inverter language, reproduced verbatim in shape from
`CryptoChainSpec.candInv` (8 closed forms over `Fin 16`). -/
def candInvFace : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

/-- The one-way predicate at toy grade (reproduced shape). REDUCIBLE so
`decide` discharges the finite claim, as in `CryptoChainSpec`. -/
@[reducible] def OneWayToyF (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInvFace i (f x) ≠ x

/-- The toy forward map, reproduced from `CryptoChainSpec.piTable`. -/
def piTableF : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

/-- **THE TOY OWF INSTANCE (PROVED):** `piTableF` escapes every candidate
inverter form (`x = 0` works against all eight). Shape only; the real face
(escape from every poly-time machine, negligible average-case failure) is
the named gap. -/
theorem oneWay_toyF : OneWayToyF piTableF := by decide

/-- The toy PRG predicate (reproduced shape): injective stretch with a
marked point outside the image. The real face (negligible distinguisher
advantage) is the named gap. -/
def PRGToyF (g : W → W × W) (outside : W × W) : Prop :=
  Function.Injective g ∧ outside ∉ Set.range g

/-- **THE TOY PRG INSTANCE (PROVED):** the doubling stretch with a fixed
offset; `(2, 2)` is provably outside the image. Proof as in
`CryptoChainSpec.prg_toy`. -/
theorem prg_toyF : PRGToyF (fun x => (x, x + 3)) (2, 2) := by
  refine ⟨fun a b h => ?_, fun hmem => ?_⟩
  · have h' : (a, a + 3) = (b, b + 3) := h
    exact congrArg Prod.fst h'
  · obtain ⟨x, hx⟩ := Set.mem_range.mp hmem
    have h2 : x = 2 ∧ x + 3 = 2 := by simpa using hx
    have hx2 : x = 2 := h2.1
    subst hx2
    exact absurd h2.2 (by decide)

/-- The toy PRF predicate (reproduced shape): distinct keys separate
somewhere. The real face (indistinguishability from random) is the gap. -/
def PRFToyF (F : W → W → W) : Prop :=
  ∀ k l : W, k ≠ l → ∃ x : W, F k x ≠ F l x

/-- **THE TOY PRF INSTANCE (PROVED):** the constant family separates at
every input. Shape only; the family is trivially distinguishable and
claims nothing. -/
theorem prf_toyF : PRFToyF (fun k _ => k) := fun k _l h => ⟨0, h⟩

/-- The same-key toy correctness form (reproduced from `CryptoChainSpec`
`PKCToy`, `:192-193`): encrypt-then-decrypt under one key returns the
message. Background vocabulary for this file; the PKC-entry FACE below
uses the split form instead (diff named there). -/
@[reducible] def PKCToyF (Enc : W → W → W) (Dec : W → W → W) : Prop :=
  ∀ k m : W, Dec k (Enc k m) = m

/-- **THE TOY SCHEME INSTANCE (PROVED):** the additive pad, same-key form,
by `decide` over the finite square. -/
theorem pkc_toyF : PKCToyF (fun k m => m + k) (fun k c => c - k) := by decide

/-- Existence shapes at toy grade (the stated crossings' conclusion form):
a one-way function's existence / a PRG's existence / a PRF family's
existence, each over the toy predicates above. -/
def OWFExistsF : Prop := ∃ f : W → W, OneWayToyF f

def PRGExistsF : Prop := ∃ (g : W → W × W) (outside : W × W), PRGToyF g outside

def PRFExistsF : Prop := ∃ F : W → W → W, PRFToyF F

/-! ### 1. FACE 1 — HILL (OWF => PRG), price: hardcore/stretch machinery -/

/-- **THE HILL PRICE (explicit named hypothesis, SPEC-GRADE-HYPOTHESIS
family):** a stretch `g` off the one-way candidate `f` — first component
the candidate itself, `g` injective, a marked point outside the range.
At the real grade this data is the hardcore-predicate / pseudoentropy /
leftover-length construction (`CryptoChainSpec` priced gap (c), `:239-242`);
here its existence is hypothesized, and the correctness of the second
component as hardcore-derived stretch is inside the price, not proved. -/
def HillPrice (f : W → W) : Prop :=
  ∃ (g : W → W × W) (outside : W × W),
    (∀ x, (g x).1 = f x) ∧ Function.Injective g ∧ outside ∉ Set.range g

/-- **HILL FACE (correspondence grade):** from a toy one-way candidate `f`
and the Hill price for `f`, a toy PRG exists. FACE ≠ CROSSING: `hf` is a
premise of the face but the proof term projects the price data (the toy
PRG predicate carries no distinguisher clause that would consume
one-wayness); the real HILL implication is not proved. -/
theorem hill_face (f : W → W) (hf : OneWayToyF f) (hPrice : HillPrice f) :
    PRGExistsF := by
  obtain ⟨g, outside, _hg, hinj, hout⟩ := hPrice
  exact ⟨g, outside, hinj, hout⟩

/-- **HILL FACE, existence form:** the stated crossing's shape
(`OWFExistsF → PRGExistsF`) with the price carried as the explicit named
hypothesis `hPrice` (for every toy one-way candidate). FACE ≠ CROSSING. -/
theorem hill_face_exists (hOWF : OWFExistsF)
    (hPrice : ∀ f : W → W, OneWayToyF f → HillPrice f) : PRGExistsF := by
  obtain ⟨f, hf⟩ := hOWF
  exact hill_face f hf (hPrice f hf)

/-- **HILL PRICE INSTANCE at `piTableF` (PROVED, toy grade):** the stretch
`x ↦ (piTableF x, x)` is injective (second coordinate) with `(0, 0)`
outside its range (`x = 0` would force `piTableF 0 = 3 = 0`). This
inhabits the price for the genuine toy candidate; it proves no general
price and upgrades no premise grade. -/
theorem hill_price_piTable : HillPrice piTableF := by
  refine ⟨fun x => (piTableF x, x), (0, 0), fun x => rfl,
    fun a b h => congrArg Prod.snd h, ?_⟩
  intro hmem
  obtain ⟨x, hx⟩ := Set.mem_range.mp hmem
  have hx2 : x = 0 := congrArg Prod.snd hx
  have h1 : piTableF x = 0 := congrArg Prod.fst hx
  subst hx2
  exact absurd h1 (by decide)

/-- **HILL FACE INSTANCE:** the face applied to the toy candidate and its
exhibited price. Conclusion is toy-grade PRG existence only. -/
theorem hill_instance : PRGExistsF :=
  hill_face piTableF oneWay_toyF hill_price_piTable

/-! ### 2. FACE 2 — GGM (PRG => PRF), price: tree / hybrid machinery -/

/-- Select a component of a stretch output by a path bit (the tree step). -/
def selW (b : Bool) (p : W × W) : W := if b then p.2 else p.1

/-- The depth-`d` tree label: walk `d` stretch steps from the key node,
steering by the low bits of `x` (`x % 2`, then `x / 2`, …). The toy shadow
of the GGM rec-stretching along a key path. -/
def ggmGo (G : W → W × W) : Nat → W → Nat → W
  | 0, k, _x => k
  | n + 1, k, x => ggmGo G n (selW (decide (x % 2 = 1)) (G k)) (x / 2)

/-- The GGM tree family at depth 4 (the `Fin 16` input's 4 bits are the
path): `F_G k x = ggmGo G 4 k x.val`. -/
def ggmF (G : W → W × W) (k x : W) : W := ggmGo G 4 k x.val

/-- **THE HYBRID-STEP PRICE (explicit named hypothesis):** at every node
pair, some next path bit keeps the two stepped nodes apart. At the real
grade the hybrid argument chains computational indistinguishability over
the leaves with a negligible advantage sum (`CryptoChainSpec` priced gap
(d), `:243-244`); here the step is a separation clause, hypothesized. -/
def GgmStep (G : W → W × W) : Prop :=
  ∀ a b : W, a ≠ b → ∃ bit : Bool, selW bit (G a) ≠ selW bit (G b)

/-- **THE GGM PRICE for a named stretch `G`:** tree-step injectivity and
the hybrid-step clause. Both are explicit hypotheses of the face. -/
def GgmPriceFor (G : W → W × W) : Prop :=
  Function.Injective G ∧ GgmStep G

/-- **Step clause from injectivity (toy grade, PROVED):** if `G a ≠ G b`
some coordinate differs; steering by that coordinate's bit separates the
stepped nodes. This discharges the hybrid-step price at toy grade only —
no advantage telescoping is involved or claimed. -/
theorem ggmStep_of_injective {G : W → W × W} (hinj : Function.Injective G) :
    GgmStep G := by
  intro a b hab
  have hG : G a ≠ G b := fun h => hab (hinj h)
  by_cases h1 : (G a).1 = (G b).1
  · refine ⟨true, ?_⟩
    have h2 : (G a).2 ≠ (G b).2 := by
      intro hc
      exact hG (Prod.ext h1 hc)
    simpa [selW] using h2
  · refine ⟨false, ?_⟩
    simpa [selW] using h1

theorem ggmGo_zero (G : W → W × W) (k : W) (x : Nat) :
    ggmGo G 0 k x = k := rfl

theorem ggmGo_succ (G : W → W × W) (d : Nat) (k : W) (x : Nat) :
    ggmGo G (d + 1) k x =
      ggmGo G d (selW (decide (x % 2 = 1)) (G k)) (x / 2) := rfl

/-- **Tree separation by depth induction (PROVED at toy grade):** from the
hybrid-step clause, for every depth `d` and distinct keys/nodes `a ≠ b`
there is a path code `x < 2 ^ d` whose labels differ. The induction is the
toy hybrid walk: step apart at the current nodes, then separate the
stepped pair by the induction hypothesis on the shifted code. -/
theorem ggmGo_separates {G : W → W × W} (hStep : GgmStep G) :
    ∀ (d : Nat) (a b : W), a ≠ b →
      ∃ x : Nat, x < 2 ^ d ∧ ggmGo G d a x ≠ ggmGo G d b x := by
  intro d
  induction d with
  | zero =>
      intro a b hab
      refine ⟨0, by decide, ?_⟩
      rw [ggmGo_zero, ggmGo_zero]
      exact hab
  | succ d ih =>
      intro a b hab
      obtain ⟨bit, hbit⟩ := hStep a b hab
      obtain ⟨y, hy, hne⟩ := ih (selW bit (G a)) (selW bit (G b)) hbit
      cases bit with
      | false =>
          refine ⟨2 * y, ?_, ?_⟩
          · rw [pow_succ]
            omega
          · have hbit' : decide ((2 * y) % 2 = 1) = false := by simp
            have hdiv : (2 * y) / 2 = y := by omega
            rw [ggmGo_succ, ggmGo_succ, hbit', hdiv]
            exact hne
      | true =>
          refine ⟨2 * y + 1, ?_, ?_⟩
          · rw [pow_succ]
            omega
          · have hbit' : decide ((2 * y + 1) % 2 = 1) = true := by
              simp [show (2 * y + 1) % 2 = 1 from by omega]
            have hdiv : (2 * y + 1) / 2 = y := by omega
            rw [ggmGo_succ, ggmGo_succ, hbit', hdiv]
            exact hne

/-- **GGM FACE (correspondence grade):** from a named stretch `G` carrying
the toy PRG predicate and the GGM price, the depth-4 tree family
separates distinct keys (`PRFToyF`). FACE ≠ CROSSING: the missed-point
clause of `PRGToyF` does no work here, and toy separation is not
indistinguishability; the real GGM implication (with its hybrid bound) is
not proved. -/
theorem ggm_face {G : W → W × W} {outside : W × W}
    (hPRG : PRGToyF G outside) (hPrice : GgmPriceFor G) :
    PRFToyF (ggmF G) := by
  intro k l hkl
  obtain ⟨x, hx, hne⟩ := ggmGo_separates hPrice.2 4 k l hkl
  refine ⟨⟨x, hx⟩, ?_⟩
  exact hne

/-- **GGM FACE, existence form (the stated crossing's shape):** toy PRG
existence implies toy PRF existence, the tree constructed in the proof
and the hybrid-step price discharged from injectivity at toy grade.
FACE ≠ CROSSING (same strain as `ggm_face`). -/
theorem ggm_face_exists (hPRG : PRGExistsF) : PRFExistsF := by
  obtain ⟨G, outside, h⟩ := hPRG
  exact ⟨ggmF G, ggm_face h ⟨h.1, ggmStep_of_injective h.1⟩⟩

/-- **GGM FACE INSTANCE (PROVED, toy grade):** the tree family over the
toy PRG witness `fun x => (x, x + 3)` separates. Toy grade only. -/
theorem ggm_toy_instance : PRFToyF (ggmF (fun x => (x, x + 3))) :=
  ggm_face prg_toyF ⟨prg_toyF.1, ggmStep_of_injective prg_toyF.1⟩

/-! ### 3. FACE 3 — PKC-ENTRY (PKE => OWF), price: security premise +
public/secret split -/

/-- **THE SPLIT-CORRECTNESS PRICE (explicit named hypothesis):** a matched
public/secret pair, `pk ≠ sk`, decrypting what the public key encrypts.
Diff from `PKCToyF` (same-key form above): the keys differ; correctness is
stated only for the matched pair, which is the split the stated crossing
prices (`CryptoChainSpec` priced gap (e), `:245-248`). -/
def PkcSplitCorrect (Enc : W → W → W) (Dec : W → W → W) (pk sk : W) : Prop :=
  pk ≠ sk ∧ ∀ m : W, Dec sk (Enc pk m) = m

/-- **THE SECURITY PRICE (explicit named hypothesis):** the encryption map
at the public key is one-way against the toy candidate language — the
toy shadow of "one-way against the adversary without the trapdoor".
Real grade (PPT adversary, negligible success): hypothesized, never
discharged here. -/
@[reducible] def PkcSecurity (Enc : W → W → W) (pk : W) : Prop :=
  ∀ i : Fin 8, ∃ m : W, candInvFace i (Enc pk m) ≠ m

/-- The full PKC-entry price for a named scheme and matched pair. -/
def PkcPrice (Enc : W → W → W) (Dec : W → W → W) (pk sk : W) : Prop :=
  PkcSplitCorrect Enc Dec pk sk ∧ PkcSecurity Enc pk

/-- **PKC-ENTRY FACE (correspondence grade):** from the split-correctness
price and the security price, a toy one-way function exists — the
encryption map at the public key. FACE ≠ CROSSING: the conclusion is the
security premise read at its witness `Enc pk` (definitionally), and the
split-correctness premise does no proof work in the face term; the real
PKE => OWF implication under PPT security is not proved. -/
theorem pkc_face {Enc : W → W → W} {Dec : W → W → W} {pk sk : W}
    (hSplit : PkcSplitCorrect Enc Dec pk sk) (hSec : PkcSecurity Enc pk) :
    OWFExistsF :=
  ⟨Enc pk, hSec⟩

/-- **PKC-ENTRY FACE, existence form (the stated crossing's shape):** a
scheme carrying the full PKC price implies toy OWF existence. FACE ≠
CROSSING (same strain as `pkc_face`). -/
theorem pkc_face_exists
    (hPKC : ∃ (Enc Dec : W → W → W) (pk sk : W), PkcPrice Enc Dec pk sk) :
    OWFExistsF := by
  obtain ⟨Enc, Dec, pk, sk, hPrice⟩ := hPKC
  exact pkc_face hPrice.1 hPrice.2

/-- The concrete split scheme at toy grade: encrypt `m + pk`, decrypt
`c + sk`; the matched pair `(3, 13)` since `3 + 13 = 16 = 0` in `Fin 16`. -/
def EncPad : W → W → W := fun pk m => m + pk

def DecPad : W → W → W := fun sk c => c + sk

/-- **SPLIT-CORRECTNESS INSTANCE (PROVED, toy grade):** `3 ≠ 13` and the
matched pair decrypts, by `decide` over the 16 messages. -/
theorem pkc_split_toy : PkcSplitCorrect EncPad DecPad 3 13 :=
  ⟨by decide, by decide⟩

/-- **SECURITY INSTANCE at the public key 3 (PROVED, toy grade):** the
encryption map `m ↦ m + 3` escapes every candidate inverter (witness
`m = 0` against all eight), by `decide`. Inhabits the security price for
this scheme only; no general premise is upgraded. -/
theorem pkc_security_toy : PkcSecurity EncPad 3 := by decide

/-- **PKC-ENTRY FACE INSTANCE:** the face applied to the split scheme.
Conclusion is toy-grade OWF existence only. -/
theorem pkc_face_instance : OWFExistsF :=
  pkc_face pkc_split_toy pkc_security_toy

/-! ### 4. Capstone — the three faces instantiated + the four toy instances -/

/-- **THE CROSSINGS-FACE SOUNDNESS (toy grade):** the four reproduced toy
instances are inhabited, and each of the three faces lands on a concrete
corridor instance (HILL at `piTableF`, GGM at the toy PRG witness,
PKC-entry at the split pad). This certifies the FACES at correspondence
grade over corridor predicates — never the crossings, whose real prices
remain hypotheses (see header strain). -/
def CrossingsFaceSound : Prop :=
  OneWayToyF piTableF ∧
  PRGToyF (fun x => (x, x + 3)) (2, 2) ∧
  PRFToyF (fun k _ => k) ∧
  PKCToyF (fun k m => m + k) (fun k c => c - k) ∧
  PRGExistsF ∧
  PRFToyF (ggmF (fun x => (x, x + 3))) ∧
  PRFExistsF ∧
  OWFExistsF

/-- The capstone, proved by the toy instances and the three face
instances. -/
theorem crossingsFace_sound_toy : CrossingsFaceSound :=
  ⟨oneWay_toyF, prg_toyF, prf_toyF, pkc_toyF,
   hill_instance, ggm_toy_instance,
   ggm_face_exists ⟨fun x => (x, x + 3), (2, 2), prg_toyF⟩,
   pkc_face_instance⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; profile reported per declaration)

The expectation: corridor proofs are `decide`/`fin_cases`/explicit finite
arguments — profiles EMPTY, `[propext]`, or `[propext, Quot.sound]`, with
0 `Classical.choice` in the corridor theorems. The banked audit below is
whatever the kernel returns, per declaration, with any delta named in the
room paper. -/

#print axioms oneWay_toyF
#print axioms prg_toyF
#print axioms prf_toyF
#print axioms pkc_toyF
#print axioms hill_face
#print axioms hill_face_exists
#print axioms hill_price_piTable
#print axioms hill_instance
#print axioms ggmStep_of_injective
#print axioms ggmGo_separates
#print axioms ggm_face
#print axioms ggm_face_exists
#print axioms ggm_toy_instance
#print axioms pkc_face
#print axioms pkc_face_exists
#print axioms pkc_split_toy
#print axioms pkc_security_toy
#print axioms pkc_face_instance
#print axioms crossingsFace_sound_toy

#check @hill_face
#check @ggm_face
#check @pkc_face
#check @crossingsFace_sound_toy

end CrossingsFaceToy
