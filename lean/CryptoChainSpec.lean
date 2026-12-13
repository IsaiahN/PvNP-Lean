import Mathlib.Tactic

/-!
# CryptoChainSpec - THE CRYPTOMANIA FORWARD CHAIN, STATED AND PRICED
(the cryptomania default lane, deliverable [1]; the record's Run 1389)

THE ONE QUESTION (the user's angle, carried verbatim in substance): CAN THE
FORWARD CHAIN'S CERTIFIABLE SHAPE BE BUILT AT THE CORRIDOR'S STANDARD - the
composition (public-key crypto exists -> a one-way function exists -> the
decision classes separate) as a kernel-checked PROPOSITIONAL COMPOSITION of
stated crossings, with each link's toy form inhabited, each real face named,
each price set, and the premise's two-grade discipline carried?

THE DEFAULT THEOREM'S KERNEL-CHECKED HOME (cited, never re-derived): the
conditional's formal object is kernel-checked at tether-lean - the upstream
`PaperLib.Computability.Complexity.OneWayFunctions.Selman` (google-deepmind/
formal-papers, pinned at the corridor's own revs) carries the bit-by-bit
inverter (`exists_polyTime_preimage_solver`: under `PEqNP` every poly-time
`f` admits a poly-time preimage solver) and `IsAverageCaseOneWay.not_pEqNP`
/ `IsWorstCaseOneWay.not_pEqNP` / `IsLengthWorstCaseOneWay.not_pEqNP` (OWF
existence -> NOT (P = NP) at all three grades) + Selman's equivalence
(Math. Systems Theory 25 (1992), 203-221). The corridor's consumption is
banked (tether-lean's CryptomaniaChain.lean, the record's Run 1266; the
audit [propext, Quot.sound] or cleaner; the first full barrel build landed
at the record's Run 1388). THIS FILE does not import it (the PvNP-Lean lane
carries mathlib only): the default link enters as a STATED HYPOTHESIS whose
statement shape matches the kernel-checked form - the correspondence face,
stated, never a re-derivation (the one-way rule: the corridor runs ON the
Tether; the two grades are never merged).

THE TWO-GRADE DISCIPLINE (Run 1271's amendment, carried):
[1] THE FORMAL GRADE: a FIXED family with PROVEN average-case inversion
    hardness - nobody has ever exhibited one; the premise stays formally
    open. Nothing here claims otherwise.
[2] THE PROTOCOL/EMPIRICAL GRADE: manufactured candidates with per-instance
    certificates - the acceptance layer's objects (Run 1202's principle:
    the fake-detection ledger is the real object's acceptance
    specification; every kill an admission test; deliverable [2] of the
    lane, next file).
The two grades are never merged; no theorem here or downstream claims
P = NP, P != NP, that any one-way function exists or does not exist.

FALSIFIER DISCIPLINE: each gap carries its pre-registered refuter (HILL:
a candidate stretch construction whose toy image test fails - the
construction refused at the toy grade, a banked negative; GGM: a keyed
family whose separation face fails at a toy cell; PKC: a correctness
counterexample - the scheme refused; DEFAULT: a kernel-recheck of the
upstream audit at tether-lean showing a delta - the correspondence face
closes). A link that fails is a banked negative.

THE HONEST SCOPE: NO P = NP claim and NO P != NP claim of any kind here or
downstream; every hypothesis, instance, gap and price is a FILTER on the
receipts, never a claim about SAT, circuits, or the world. The route-ceiling
clause holds: this lane is CONDITIONAL - proving the premise unconditionally
would be a hardness campaign, which the corridor does not attempt. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace CryptoChain

/-! ### 0. THE TOY WORLD (the spec grade's finite stand-in)

The toy domain: 4-bit strings (`Fin 16`). The real faces (unbounded inputs
under a poly-time machine model; negligible inversion hardness averaged
over the standard ensemble) are the NAMED GAPS throughout; the toy
certifies the chain's SHAPE and the links' TOY INHABITATION, never the
real faces. -/

abbrev W := Fin 16

/-- THE ONE-WAY PREDICATE (toy grade): the forward map escapes the stated
candidate-inverter language - for every inverter form in the toy
adversary's language there is an input the form fails to invert. The toy
adversary is a FIXED FINITE LIST of closed forms; the real adversary is
every poly-time machine (the named gap: the toy language
UNDER-represents it, so the toy's escape certifies the SHAPE of the
one-way face, never its real content). -/
def candInv : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

/-- The one-way predicate at toy grade, over the candidate language.
REDUCIBLE so `decide` can unfold it and discharge the finite claim
classical-free. -/
@[reducible] def OneWayToy (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInv i (f x) ≠ x

/-! ### 1. THE FOUR CROSSINGS (stated hypotheses - each one's kernel-checked
or standard home named; none proved here; the composition proves their
SHAPE)

**H-OWF2SEP (the DEFAULT LINK - the angle's core).** Stated: a fixed-family
one-way function's existence implies the decision classes do not collapse.
THE KERNEL-CHECKED HOME: tether-lean's CryptomaniaChain consumption of
`PaperLib.Computability.Complexity.OneWayFunctions.Selman` (the bit-by-bit
inverter; `not_pEqNP` at the three grades; Selman's equivalence, Math.
Systems Theory 25 (1992)). The statement shape below is the SPEC GRADE's
stand-in over abstract existence props; the formal grade's content is the
upstream theorem's, consumed at Run 1266.

**H-OWF2PRG (HILL).** Stated: a one-way function's existence implies a
pseudorandom generator's existence. THE PRICE (the heaviest link): the
construction (the pseudoentropy generator: the hardcore-predicate
machinery, the leftover length lemma) - stated, priced, NEVER faked as a
theorem here. The pre-registered refuter: a candidate stretch construction
whose toy image test fails at a toy cell - refused at the toy grade, a
banked negative.

**H-PRG2PRF (GGM).** Stated: a pseudorandom generator's existence implies a
pseudorandom function family's existence. THE PRICE: the tree construction
(the rec stretching, the hybrid argument over the leaves). The
pre-registered refuter: a keyed family whose separation face fails at a
toy cell.

**H-PKC2OWF (the public-key entry).** Stated: a public-key encryption
scheme's existence implies a one-way function's existence. THE PRICE: the
scheme's encryption map (under the scheme's security premise) shown
one-way; the real face carries the PUBLIC/SECRET SPLIT and the SECURITY
premise (both named gaps below). The pre-registered refuter: a scheme
whose correctness face fails at a toy cell - the scheme refused. -/

/-! ### 2. THE TOY INSTANCES (each PROVED at toy scale - decide and rfl
only, no new axioms) -/

/-- **THE TOY FORWARD MAP:** an explicit table (the forward face is cheap:
total, finitely evaluable - the toy stand-in for poly-time computability;
the REAL cheap face is the named gap). -/
def piTable : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

/-- **THE TOY OWF INSTANCE (PROVED):** the table escapes every candidate
inverter form - each closed form in the toy adversary's language fails to
invert the table at some input (the witness `x = 0` works against all
eight: the table maps 0 to 3, and no candidate form carries 3 back to 0).
This certifies the one-way face's SHAPE (escape from a stated language);
the real face (escape from every poly-time machine, with negligible
average-case failure) is the named gap. -/
theorem oneWay_toy : OneWayToy piTable := by decide

/-- **THE PSEUDORANDOM GENERATOR PREDICATE (toy grade):** the stretch -
the output space is strictly larger than the seed space (here `W` ->
`W × W`, 4 bits to 8) - and the toy pseudorandomness stand-in: a MARKED
point of the codomain lies OUTSIDE the generator's image (the toy test
language = image membership cannot reach the marked point; the real
face: every poly-time distinguisher's advantage negligible - the named
gap). -/
def PRGToy (g : W → W × W) (outside : W × W) : Prop :=
  Function.Injective g ∧ outside ∉ Set.range g

/-- **THE TOY PRG INSTANCE (PROVED):** the doubling stretch with a fixed
offset - injective (the first coordinate determines everything), with
`(2, 2)` provably outside the image (it would force `2 + 3 = 2`). -/
theorem prg_toy : PRGToy (fun x => (x, x + 3)) (2, 2) := by
  refine ⟨fun a b h => ?_, fun hmem => ?_⟩
  · have h' : (a, a + 3) = (b, b + 3) := h
    exact congrArg Prod.fst h'
  · obtain ⟨x, hx⟩ := Set.mem_range.mp hmem
    have h2 : x = 2 ∧ x + 3 = 2 := by simpa using hx
    have hx2 : x = 2 := h2.1
    subst hx2
    exact absurd h2.2 (by decide)

/-- **THE PSEUDORANDOM FUNCTION PREDICATE (toy grade):** the keyed family
SEPARATES - distinct keys yield functions that differ somewhere (the toy
stand-in for pseudorandomness: no efficient test tells the family from
random - the named gap). -/
def PRFToy (F : W → W → W) : Prop :=
  ∀ k l : W, k ≠ l → ∃ x : W, F k x ≠ F l x

/-- **THE TOY PRF INSTANCE (PROVED):** the constant family - the
separation face's SHAPE at toy scale (distinct keys differ at every
input). The real face (indistinguishability from random under every
poly-time test) is the named gap: the toy family is trivially
distinguishable and claims nothing. -/
theorem prf_toy : PRFToy (fun k _ => k) := fun k _l h => ⟨0, h⟩

/-- **THE PUBLIC-KEY SCHEME'S CORRECTNESS FACE (toy grade):** encrypting
under the key and decrypting under the same key returns the message.
REDUCIBLE so `decide` can unfold it (the finite square, classical-free).
THE NAMED GAP: the PUBLIC/SECRET SPLIT (the toy's keys coincide - the real
face: the secret key inverts what the public key cannot) and the SECURITY
premise (the scheme's one-wayness under the adversary). The toy certifies
the correctness shape only. -/
@[reducible] def PKCToy (Enc : W → W → W) (Dec : W → W → W) : Prop :=
  ∀ k m : W, Dec k (Enc k m) = m

/-- **THE TOY SCHEME INSTANCE (PROVED):** the additive pad - `(m + k) - k
= m` at every key and message, discharged by `decide` over the finite
square (classical-free). -/
theorem pkc_toy : PKCToy (fun k m => m + k) (fun k c => c - k) := by decide

/-! ### 3. THE COMPOSITION (the spec's certified content - the pure
propositional shape, proved; every premise stays a hypothesis) -/

/-- **THE COMPOSED DEFAULT CHAIN:** if public-key crypto's existence
implies a one-way function's existence, and a one-way function's existence
implies the decision classes do not collapse, then any public-key
scheme's existence implies the classes do not collapse. This is the
angle's "proves the answer by default" line at its certified core: the
DEFAULT follows from the ENTRY crossing plus the kernel-checked link -
proven here as propositional composition. -/
theorem composed_default
    (OWFExists PKCExists PEqNP : Prop)
    (hKO : PKCExists → OWFExists) (hOS : OWFExists → ¬PEqNP)
    (pkc : PKCExists) : ¬PEqNP :=
  hOS (hKO pkc)

/-- **THE FULL CRYPTOMANIA CHAIN (the four crossings composed):** the
forward chain (OWF -> PRG -> PRF -> PKC) banked WITH the default link -
one-way functions landing in public-key crypto AND in the classes'
separation SIMULTANEOUSLY. The premise's existence stays the formally
open face (the two-grade discipline); the composition's shape is the
kernel-checked content. -/
theorem cryptomania_chain
    (OWFExists PRGExists PRFExists PKCExists PEqNP : Prop)
    (hOP : OWFExists → PRGExists) (hPR : PRGExists → PRFExists)
    (hPK : PRFExists → PKCExists) (hOS : OWFExists → ¬PEqNP)
    (hf : OWFExists) : PRFExists ∧ PKCExists ∧ ¬PEqNP :=
  ⟨hPR (hOP hf), hPK (hPR (hOP hf)), hOS hf⟩

/-! ### 4. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE CHEAP FACE'S REAL FORM: poly-time computability of the forward
    map under a machine model (the upstream's `ComputableInPolyTime` over
    mathlib's `Turing.FinTM2` - the kernel-checked form lives at
    tether-lean via PaperLib; the PvNP-Lean lane states the shape only).
(b) THE HARDNESS FACE'S REAL FORM: negligible average-case inversion
    failure over the standard ensemble (`avgInversionSuccessProb`, the
    `n^(-c)` bound - upstream, kernel-checked). The toy's finite escape
    certifies the shape, never this.
(c) HILL'S CONSTRUCTION (OWF -> PRG): the lane's heaviest price - the
    hardcore-predicate machinery (the bit, the leftover length lemma),
    kernel-checkable in the corpus's form IF built; priced as a future
    pass, never faked.
(d) GGM'S TREE (PRG -> PRF): the rec stretching + the hybrid argument
    over the leaves - priced.
(e) THE PUBLIC/SECRET SPLIT + THE SECURITY PREMISE (the PKC entry's real
    faces): the toy's keys coincide by design; the split is what makes
    the entry crossing's real proof carry content (the encryption map
    one-way AGAINST the adversary WITHOUT the trapdoor).
(f) THE ACCEPTANCE LAYER (deliverable [2], the next file): the
    manufactured-candidate program - Run 1202's principle (every kill an
    admission test; the checks define the object) applied to OWF
    candidates; the mating to the witness-forward hunt (N4's
    structure-robustness: in-window instance engineering is FREE - the
    hardness floor follows by the mass lemma); the time-budget face
    banked at Run 1389 (the hardness certificate is a TIME-BUDGET
    certificate - the wall as a per-cell list keyed by budget).
THE ROUTE-CEILING ALIGNMENT: this lane is conditional end to end. Proving
the premise unconditionally would be a hardness campaign - the corridor
does not attempt lower bounds against any circuit class; the premise is
hunted at the manufactured grade through the acceptance layer, and the
formal grade stays open. -/

/-! ### 5. THE SPECIFICATION'S TOY-SOUNDNESS (the capstone) -/

/-- **THE SPECIFICATION'S CAPSTONE:** the four toy instances are
SIMULTANEOUSLY inhabited - the forward chain's specification is
non-vacuous at toy scale, every clause over the self-contained vocabulary.
This certifies the SPECIFICATION (each real-instance proof is a priced
extension of a stated crossing whose toy shape is inhabited), never the
real crossings: the filters remain filters. -/
def CryptoChainSound : Prop :=
  OneWayToy piTable ∧
  PRGToy (fun x => (x, x + 3)) (2, 2) ∧
  PRFToy (fun k _ => k) ∧
  PKCToy (fun k m => m + k) (fun k c => c - k)

/-- The capstone, proved by the four toy instances. -/
theorem cryptoChain_sound_toy : CryptoChainSound :=
  ⟨oneWay_toy, prg_toy, prf_toy, pkc_toy⟩

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the toy proofs are decide/fin_cases over finite
structures - the profiles should be EMPTY or [propext] (the corpus's clean
standard). The composition theorems are propositional - empty. The record
banks whatever the audit returns, per theorem, with any delta named. -/

#print axioms oneWay_toy
#print axioms prg_toy
#print axioms prf_toy
#print axioms pkc_toy
#print axioms composed_default
#print axioms cryptomania_chain
#print axioms cryptoChain_sound_toy

#check @OneWayToy
#check @PRGToy
#check @PRFToy
#check @PKCToy
#check @CryptoChainSound

end CryptoChain
