import LeanReceipts.SeamCoverage
import Mathlib.Tactic

/-!
# SeamDonTagM1 - Run 1082's M1 PROOF PASS: THE OR-STEP ASSEMBLY

THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12): the
routing rows below hand the named gap / mint / decision to "Isaiah" (the
person-name); each reads as handed to THE GROUND MAINTAINER (the office) -
roles bind to offices, not people (the relationship-relative law; the
occupant's operation delegated to the loop, Run 1055/1336). No identifier,
theorem or type changed by this row. Nothing here is, or supports, a
P-versus-NP claim. P VS NP: OPEN.

Fired per Run 1082's row SEAM-M1 under the standing delegation (the uniform
programme's M1 proof pass). THE LEMMA (`carried_or_step`): from the first
child's even or local donation, the or-rooted accepted carrier's `Carried`
follows - U6 at 0 via the LANDED `nc_or_root_first` plus the donation at
offset 3 via the LANDED `por_flip` (whose conclusion is literally
`satOfBits ([111] ++ flipAt w1 j ++ w2) = true`). Bookkeeping over the LANDED
pieces ONLY - por_flip, nc_or_root_first, parseLen_commit_disj_drop,
parseLen_append, satOfBits_eq_satF, satF_true_witness, satF_true_intro,
flipAt_length, drop_append_of_le - NOTHING re-proved. The one glue piece
(§0: flipAt over an append) is proven here from flipAt's own recursion: the
landed module has no flip-over-append lemma.

THE NAMED MINT (flagged, part of this build per the delegation's correction
of Run 1082's do-not-bundle line): the `DonTag` inductive predicate with the
draft's three constructors - LOCAL = the span's parse untouched (U1's
clause), EVEN = exact-fit SAT re-parse (por_flip's exact certificate),
ODD = non-tautology re-parse (the NOT-step's donation class) - plus the
drafted candidate `SeamSpec`. MINT NOTE (the definitional mint Run 1082
left open, resolved here so the pass can state its lemma): the draft's
constructor-args form does not elaborate as a standalone Prop application
(`DonTag.even s p` would place s and p on the constructor's PROOF
arguments), so each constructor's certificate is factored into a named
predicate (DonLocal / DonEven / DonOdd, content identical to the draft's
h1/h2/h3 conjuncts) and the ONE inductive DonTag wraps them;
`DonEven s p OR DonLocal s p` then IS a Prop and SeamSpec elaborates as
drafted. The mint is named for Isaiah (the inductive-predicate form versus
the explicit-conjunction form remains his call); the certificate content is
byte-faithful to watson_seam_spec.md Loop 5.

THE TIGHTNESS-FRONTIER HAND-TEST (Run 1082's seamZ test, kernel-verified,
not hand-waved): seamZ = 111100000. CONFIRMED: `seamZ_even_1` (even at 1,
the shift witness: the re-parse neg (conj F F) is exact-fit AND SAT),
`seamZ_odd_0` (odd at 0, the U6 witness: the re-parse vb is a non-tautology),
`seamZ_not_even_0` (the spec's "NOT exact-fit (no even tag)" at 0), and
`seamZ_spec_point` (the DonTag admits seamZ at the level SeamSpec's two
donation clauses consume: even at 1, odd at 0). THE HONEST RESIDUE AT THE
FRONTIER: the spec's loop-4 hand-check line claimed odd at 1 as well; the
kernel REFUTES it (`seamZ_not_odd_1`): flipAt seamZ 1 re-parses to
neg (conj F F) = neg F, which IS a tautology (the spec's own loop-2 line
names exactly this status: "neg fls is SAT and a tautology"), so
satF (Form.neg f') = false and the odd condition cannot hold. Banked as a
refutation of the hand-check LINE, not of the tag structure: seamZ still
carries even at 1 and odd at 0, so both SeamSpec donation clauses remain
satisfiable at the frontier.

THE HONEST RESIDUE (what M1 does NOT cover): M2 (the not-step assembly, the
parity swap), M3 (the status lemma, the one new proof content), M4 (the
induction assembly over the sub-parses of accepted carriers), M5 (the shift
family's six-configuration enumeration, the campaign remainder), and the
window tag-decide (the tags' base-case verification over the 512-string
window). Nothing here discharges the SeamObligation; M1 converts only the
or-step's first piece of its content from definition to theorem. One pricing
observation banked for M2/M4 while composing: the or-step's even-tag LANDING
onto the parent (DonEven at offset 3) additionally needs the second child's
exact fit (m = w2.length), because the parent's flipped re-parse consumes
k + m + 3; the Carried conclusion needs no such condition.

THE CRASH GUARD HONORED: one lean build (this module), serial (two foreign
lean/lake processes observed live and waited out to lane-clear before every
invocation), no concurrent build. Toolchain pinned +leanprover/lean4:v4.36.0
on every lake invocation. NO P=NP OR P!=NP CLAIM of any kind here or
downstream; the filters remain filters. No TETHER_VPVNP_TRANSFER_RECORD.md
stamp (the main session stamps). Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace SeamCov

/-! ### §0 The flip-over-append helpers (the glue M1 needs; the landed
module has no flip-over-append lemma, so this is proven from flipAt's own
recursion - bookkeeping, not a re-proof of any landed step) -/

/-- Flipping inside the PREFIX of an append preserves the suffix. -/
theorem flipAt_append_lt (a b : List Bool) (j : Nat) (hj : j < a.length) :
    flipAt (a ++ b) j = flipAt a j ++ b := by
  revert j
  induction a with
  | nil => intro j hj; simp at hj
  | cons x a' ih =>
      intro j hj
      cases j with
      | zero => simp only [flipAt, List.cons_append]
      | succ j' =>
          have hj' : j' < a'.length := by
            have := hj; simp only [List.length_cons] at this; omega
          simp only [List.cons_append]
          rw [flipAt, flipAt, ih j' hj', List.cons_append]

/-- Flipping inside the SUFFIX of an append shifts the flip past the prefix
(the lemma is unconditional in j; the donation use has j < b.length). -/
theorem flipAt_append_ge (a b : List Bool) (j : Nat) :
    flipAt (a ++ b) (a.length + j) = a ++ flipAt b j := by
  induction a with
  | nil => simp
  | cons x a' ih =>
      simp only [List.cons_append, List.length_cons]
      rw [(by omega : (a'.length + 1) + j = a'.length + j + 1), flipAt, ih]

/-- The or-root's flat form: the flip at offset 3 + j inside the first
child's span (w1), with the second child w2 trailing. -/
theorem flipAt_111_split (w1 w2 : List Bool) (j : Nat) (hj : j < w1.length) :
    flipAt (([true, true, true] : List Bool) ++ w1 ++ w2) (3 + j)
      = [true, true, true] ++ flipAt w1 j ++ w2 := by
  have hlen3 : List.length ([true, true, true] : List Bool) = 3 := rfl
  have h1len : (([true, true, true] : List Bool) ++ w1).length = 3 + w1.length := by
    rw [List.length_append, hlen3]
  have hstep1 := flipAt_append_lt (([true, true, true] : List Bool) ++ w1) w2 (3 + j)
    (by have := h1len; have := hj; omega)
  rw [hstep1]
  have h2 := flipAt_append_ge ([true, true, true] : List Bool) w1 j
  rw [show List.length ([true, true, true] : List Bool) + j = 3 + j from rfl] at h2
  rw [h2]

/-! ### §1 THE NAMED MINT: the DonTag donation tags + the strengthened
hypothesis candidate (Run 1082's draft; MINT FLAGGED; certificates factored
as the mint note above records) -/

/-- The LOCAL donation certificate (the DonTag.local constructor's content,
U1's clause: the span's parse is untouched by the flip; donates through ANY
composition). -/
def DonLocal (s : List Bool) (p : Nat) : Prop :=
  p < s.length ∧
  ∃ f : Form, ∃ k : Nat,
    parseLen s = some (f, k) ∧ parseLen (flipAt s p) = some (f, k)

/-- The EVEN donation certificate (the DonTag.even constructor's content,
por_flip's exact certificate h1'/hk'/hsat: exact fit + SAT re-parse; the
or-step's donation). -/
def DonEven (s : List Bool) (p : Nat) : Prop :=
  p < s.length ∧ satOfBits (flipAt s p) = true ∧
  ∃ f' : Form,
    parseLen (flipAt s p) = some (f', (flipAt s p).length) ∧ satF f' = true

/-- The ODD donation certificate (the DonTag.odd constructor's content, the
NOT-step's donation class: the flipped span's re-parse is a NON-TAUTOLOGY;
the landed instances are pnot_flip's tableEq, the U3/U4/U8 normal-form
landings, satF_swapV's var interchange, and satF_neg_of_false's
not-of-UNSAT engine). -/
def DonOdd (s : List Bool) (p : Nat) : Prop :=
  p < s.length ∧ satOfBits (flipAt s p) = true ∧
  ∃ f' : Form, ∃ k' : Nat,
    parseLen (flipAt s p) = some (f', k') ∧ satF (Form.neg f') = true

/-- **THE DONATION TAGS** (the named mint, flagged): ONE inductive predicate
with the draft's three constructors, each wrapping its certificate class
(see the mint note at the module head). CANDIDATE status: the tags'
availability at every accepted carrier is the conjecture the strengthened
induction carries (M2-M4 plus the window tag-decide), not something this
module claims. -/
inductive DonTag : List Bool → Nat → Prop
  | local {s : List Bool} {p : Nat} (h : DonLocal s p) : DonTag s p
  | even {s : List Bool} {p : Nat} (h : DonEven s p) : DonTag s p
  | odd {s : List Bool} {p : Nat} (h : DonOdd s p) : DonTag s p

/-- **THE STRENGTHENED HYPOTHESIS, candidate P'** (Run 1082's draft, landed
with the certificates factored as above; CANDIDATE - nothing here discharges
its availability clauses; that is M2-M4's content plus the window
tag-decide). -/
def SeamSpec : Prop :=
  ∀ (n : Nat) (s : List Bool), 5 ≤ n → s.length = n → satOfBits s = true →
    Carried s ∧
    (∃ p : Nat, DonEven s p ∨ DonLocal s p) ∧
    (∃ q : Nat, DonOdd s q ∨ DonLocal s q)

/-! ### §2 M1: THE OR-STEP ASSEMBLY (Run 1082's row SEAM-M1) -/

/-- **M1, the or-step assembly**: from the first child's even or local
donation, the or-rooted accepted carrier is carried - U6 at 0
(`nc_or_root_first`, the or-root's first witness) plus the donation at
offset 3 (`por_flip`, the LANDED exact propagation). The child's exact-fit
parse and the second child's parse price the composition context. In the
local branch the parent's own acceptance prices the disjunction's SAT side
(`satOfBits_eq_satF` + `parseLen_commit_disj_drop`). Bookkeeping over the
LANDED pieces; no new proof content. -/
theorem carried_or_step (w1 w2 : List Bool) (j : Nat) (f g : Form) (k m : Nat)
    (h1 : parseLen w1 = some (f, k)) (hk : k = w1.length)
    (h2 : parseLen w2 = some (g, m))
    (hacc : satOfBits (([true, true, true] : List Bool) ++ w1 ++ w2) = true)
    (hdon : DonEven w1 j ∨ DonLocal w1 j) :
    Carried (([true, true, true] : List Bool) ++ w1 ++ w2) := by
  have hlen3 : List.length ([true, true, true] : List Bool) = 3 := rfl
  have hlen : (([true, true, true] : List Bool) ++ w1 ++ w2).length
      = 3 + w1.length + w2.length := by
    rw [List.length_append, List.length_append, hlen3]
  have hwl : (w1 ++ w2).length = w1.length + w2.length := by
    rw [List.length_append]
  have hj : j < w1.length := by
    rcases hdon with he | hl
    · obtain ⟨hjp, -, -⟩ := he
      exact hjp
    · obtain ⟨hjp, -⟩ := hl
      exact hjp
  have hflip2 := flipAt_111_split w1 w2 j hj
  refine ⟨0, 3 + j, ?_, ?_, ?_, ?_, ?_⟩
  · have := hlen; omega
  · have := hlen; have := hj; omega
  · intro hh; omega
  · exact nc_or_root_first (([true, true, true] : List Bool) ++ w1 ++ w2)
      (by have := hlen; omega) rfl rfl
  · rcases hdon with he | hl
    · -- the even donation: por_flip's exact certificate, verbatim
      obtain ⟨-, -, ⟨f', h1', hsatf'⟩⟩ := he
      have hpor := por_flip w1 w2 j f' g ((flipAt w1 j).length) m h1' rfl h2
        (Or.inl hsatf')
      simp only [contrastiveAt, hflip2, hpor, Bool.not_true]
    · -- the local donation: the tag's parse IS the child's exact-fit parse
      obtain ⟨-, ⟨f0, k0, hp0, hp1⟩⟩ := hl
      have heq := hp0
      rw [h1] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hk' : k = (flipAt w1 j).length := by rw [hk, flipAt_length]
      -- the parent's acceptance prices the disjunction's SAT side
      have h12 : parseLen (w1 ++ w2) = some (f, k) := parseLen_append w1 f k h1 w2
      have h22 : parseLen ((w1 ++ w2).drop k) = some (g, m) := by
        have hdrop : (w1 ++ w2).drop k = w2 := by
          rw [hk, drop_append_of_le w1 w2 w1.length (by omega), List.drop_length,
            List.nil_append]
        rw [hdrop]
        exact h2
      have hparse : parseLen (true :: true :: true :: (w1 ++ w2))
          = some (Form.disj f g, k + m + 3) :=
        parseLen_commit_disj_drop (w1 ++ w2) f g k m h12 h22
      have hsatF : satF (Form.disj f g) = true := by
        have hsatEq := satOfBits_eq_satF (([true, true, true] : List Bool) ++ w1 ++ w2)
          (Form.disj f g) (k + m + 3) hparse
        rw [hacc] at hsatEq
        exact hsatEq.symm
      have hsplit : satF f = true ∨ satF g = true := by
        obtain ⟨x, y, hx⟩ := satF_true_witness hsatF
        cases hfx : evalF f x y with
        | true => exact Or.inl (satF_true_intro hfx)
        | false =>
            have hx' : evalF f x y || evalF g x y = true := hx
            rw [hfx] at hx'
            exact Or.inr (satF_true_intro hx')
      have hpor := por_flip w1 w2 j f g k m hp1 hk' h2 hsplit
      simp only [contrastiveAt, hflip2, hpor, Bool.not_true]

/-! ### §3 THE TIGHTNESS-FRONTIER HAND-TEST (Run 1082's seamZ test,
kernel-verified, not hand-waved) -/

/-- The U6 witness's re-parse: flipAt seamZ 0 = 011 + trail = vb at 3. -/
theorem seamZ_flip0_parse : parseLen (flipAt seamZ 0) = some (Form.vb, 3) := by rfl

/-- The shift witness's re-parse: flipAt seamZ 1 = 10 ++ 11000000
= neg (conj F F) at 9, exact fit. -/
theorem seamZ_flip1_parse :
    parseLen (flipAt seamZ 1)
      = some (Form.neg (Form.conj Form.fls Form.fls), 9) := by rfl

/-- EVEN AT 1 (the spec's loop-4 line, kernel-confirmed): the shift witness's
re-parse neg (conj F F) is exact-fit AND SAT (the not-of-UNSAT engine,
satF_neg_of_false). -/
theorem seamZ_even_1 : DonEven seamZ 1 := by
  refine ⟨by decide, seamZ_witness1, ?_⟩
  refine ⟨Form.neg (Form.conj Form.fls Form.fls), ?_, ?_⟩
  · rfl
  · exact satF_neg_of_false (by rfl)

/-- ODD AT 0 (the spec's loop-4 line, kernel-confirmed): the U6 witness's
re-parse vb is a non-tautology (satF (Form.neg vb) = true). -/
theorem seamZ_odd_0 : DonOdd seamZ 0 := by
  refine ⟨by decide, seamZ_witness0, ?_⟩
  refine ⟨Form.vb, 3, seamZ_flip0_parse, ?_⟩
  rfl

/-- THE FRONTIER'S NEGATIVE 1 (kernel-confirmed, the spec's "NOT exact-fit
(no even tag)" at 0): the U6 witness's re-parse consumed 3, not 9. -/
theorem seamZ_not_even_0 : ¬ DonEven seamZ 0 := by
  intro h
  obtain ⟨-, -, ⟨f', hp, -⟩⟩ := h
  rw [seamZ_flip0_parse, flipAt_length] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  exact absurd hp.2 (by decide)

/-- **THE HONEST RESIDUE AT THE FRONTIER** (kernel-confirmed refutation): the
spec's loop-4 hand-check claimed odd at 1 as well; IT DOES NOT HOLD. The
shift witness's re-parse is neg (conj F F) = neg F, a TAUTOLOGY (the spec's
own loop-2 line names the status: "neg fls is SAT and a tautology"), so
satF (Form.neg f') = false and the odd condition cannot hold. Banked as a
refutation of the hand-check LINE, not of the tag structure: seamZ still
carries even at 1 and odd at 0, so both SeamSpec donation clauses remain
satisfiable at the frontier (`seamZ_spec_point`). -/
theorem seamZ_not_odd_1 : ¬ DonOdd seamZ 1 := by
  intro h
  obtain ⟨-, -, ⟨f', k', hp, hs⟩⟩ := h
  rw [seamZ_flip1_parse] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  rw [satF_neg_neg] at hs
  have hf : satF (Form.conj Form.fls Form.fls) = false := by rfl
  rw [hf] at hs
  exact Bool.noConfusion hs

/-- The MINT admits seamZ's even side: DonTag.even wraps seamZ_even_1. -/
theorem seamZ_tag_even : DonTag seamZ 1 := DonTag.even seamZ_even_1

/-- The MINT admits seamZ's odd side: DonTag.odd wraps seamZ_odd_0. -/
theorem seamZ_tag_odd : DonTag seamZ 0 := DonTag.odd seamZ_odd_0

/-- The DonTag admits seamZ's even/local clause: at 1, by the shift witness. -/
theorem seamZ_spec_even : ∃ p : Nat, DonEven seamZ p ∨ DonLocal seamZ p :=
  ⟨1, Or.inl seamZ_even_1⟩

/-- The DonTag admits seamZ's odd/local clause: at 0, by the U6 witness. -/
theorem seamZ_spec_odd : ∃ q : Nat, DonOdd seamZ q ∨ DonLocal seamZ q :=
  ⟨0, Or.inl seamZ_odd_0⟩

/-- THE SEAMZ TEST POINT (the DonTag admits the tightness frontier):
Carried (seamZ_carried, landed Run 935) AND the even/local clause (at 1)
AND the odd/local clause (at 0) - the frontier base point's SeamSpec body,
minus the width hypotheses (seamZ is at n = 9). -/
theorem seamZ_spec_point :
    Carried seamZ ∧
    (∃ p : Nat, DonEven seamZ p ∨ DonLocal seamZ p) ∧
    (∃ q : Nat, DonOdd seamZ q ∨ DonLocal seamZ q) :=
  ⟨seamZ_carried, seamZ_spec_even, seamZ_spec_odd⟩

end SeamCov
