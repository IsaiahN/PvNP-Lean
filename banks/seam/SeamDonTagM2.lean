import LeanReceipts.SeamDonTagM1
import Mathlib.Tactic

/-!
# SeamDonTagM2 - Run 1082's M2 PROOF PASS: THE NOT-STEP ASSEMBLY

Fired per Run 1099's recommendation (the M2-next line, under the standing
delegation; the uniform programme's M2 proof pass). THE LEMMA
(`carried_not_step`): from the first child's ODD donation (or its LOCAL
donation), the not-rooted accepted carrier `[10] ++ w ++ rest` IS CARRIED -
the kit witness (U3 at 2 for the 1-headed child, U4 at 3 for the 01-headed
child, U8 at 3 for the 00-headed child, or the trailing U1 when the parent
has slack past the consumed span) plus the donation at offset 2, with the
PARITY SWAP: the child's ODD certificate (the flipped re-parse is a
NON-TAUTOLOGY) is exactly the flipped parent's acceptance at offset 2,
because the not-root adds exactly one negation.

COMPOSED FROM THE LANDED PIECES ONLY - parseLen_append, parseLen_commit_neg,
parseLen_commit_fls, parseLen_commit_va, satOfBits_eq_satF, u1_trailing,
nc_not_root_first, nc_not_f_var, nc_not_f_coalesce (ALL THREE nc_not_*
lemmas consumed), pnot_flip (the LOCAL branch's propagation, the landed
P-not), tableEq_refl, the banked two-step tower-parity instance
tableEq_neg_neg (via satF_of_tableEq; evalF_tower_parity is its general
engine), satF's rfl-computations - plus Run 1082's mint (DonLocal / DonEven
/ DonOdd) and SeamDonTagM1's landed flip-over-append helpers
(flipAt_append_lt, flipAt_append_ge). NOTHING re-proved. The glue (the
not-root's flip decomposition, and the one 1-headed-parse unfolding) is
composed from landed forms; the landed module has no 10-headed
flip-over-append lemma and no 1-headed parse-shape lemma.

THE PARITY SWAP, LANDED AS TAG BOOKKEEPING (M4's consumption):
 - the child's ODD donation lands as the parent's EVEN tag at offset 2, IF
   the flipped child's re-parse is exact-fit (k' = w.length) - the not-step's
   analogue of Run 1099's finding (b) (the or-step's second-child exact-fit
   condition); the Carried conclusion needs no such condition;
 - the child's EVEN donation lands as the parent's ODD tag at offset 2, IF
   the flipped child's re-parse is ALSO a non-tautology - and the
   kernel-verified counterinstance (swapEvenOdd_counter) shows the condition
   is NECESSARY: the spec's loop-5 line "the child's even donation lands as
   the parent's odd donation" is NOT unconditional; M4's bookkeeping must
   state it.

THE SCOPE FINDING (stated honestly in carried_not_step's hscope): the
assembly closes UNLESS the parent is exact-fit with no trailing slack AND
the donation sits at the child's first position AND the child is 11-headed
(w[1] = 1). In that one case the kit witness (U3 at 2) and the donation
(offset 2) COLLIDE and nothing in the lemma's hypotheses produces a second
witness (the census-rescued second witness needs the child's own deeper
structure). Run 1082's row SEAM-M2 falsifier list did not name this case;
it is M4's routing business. Every OTHER collision is dissolved by the
donation's own certificate (the flip re-parses to F, whose satOfBits value
FALSE kills the ODD certificate's acceptance conjunct, or whose closed form
conflicts with the child's own parse and kills the LOCAL certificate), by
the closed commit forms (parseLen_commit_fls, parseLen_commit_va, and the
none-parses), or by exact-fit arithmetic (the 00-headed child consumes 2,
so it never exact-fits a 5+-bit parent over a 3+-bit child).

THE HONEST RESIDUE (what M2 does NOT cover): M3 (the status lemma, the one
new proof content), M4 (the induction assembly over the sub-parses of
accepted carriers, plus the two donation-bookkeeping conditions banked
here), M5 (the shift family's six-configuration enumeration, the campaign
remainder), the window tag-decide (the tags' base-case verification), and
the 11-headed j = 0 scope case above. Nothing here discharges the
SeamObligation; M2 converts only the not-step's first piece of its content
from definition to theorem. NO P=NP OR P!=NP CLAIM of any kind here or
downstream; the filters remain filters. No TETHER_VPVNP_TRANSFER_RECORD.md
stamp (the main session stamps). Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace SeamCov

/-! ### §0 The not-root's flip decomposition (glue; composed from
SeamDonTagM1's LANDED flipAt_append_lt / flipAt_append_ge) -/

/-- Flipping at offset 2 + j inside the not-rooted parent is flipping at j
inside the child span, with the `10` head and the rest trailing. -/
theorem flipAt_10_split (w rest : List Bool) (j : Nat) (hj : j < w.length) :
    flipAt (([true, false] : List Bool) ++ w ++ rest) (2 + j)
      = [true, false] ++ flipAt w j ++ rest := by
  have hlen2 : List.length ([true, false] : List Bool) = 2 := rfl
  have h1len : (([true, false] : List Bool) ++ w).length = 2 + w.length := by
    rw [List.length_append, hlen2]
  have hstep1 := flipAt_append_lt (([true, false] : List Bool) ++ w) rest (2 + j)
    (by have := h1len; have := hj; omega)
  rw [hstep1]
  have h2 := flipAt_append_ge ([true, false] : List Bool) w j
  rw [show List.length ([true, false] : List Bool) + j = 2 + j from rfl] at h2
  rw [h2]

/-- The exact-fit special form (no trailing rest). -/
theorem flipAt_10_split_exact (w : List Bool) (j : Nat) (hj : j < w.length) :
    flipAt (([true, false] : List Bool) ++ w) (2 + j)
      = [true, false] ++ flipAt w j := by
  have h := flipAt_10_split w [] j hj
  simp only [List.append_nil] at h
  exact h

/-- Both donation kinds carry a parse certificate for the flipped span
(the kind-agnostic extraction the kills consume). -/
theorem hflip_cert {w : List Bool} {j : Nat}
    (hdon : DonOdd w j ∨ DonLocal w j) :
    ∃ g : Form, ∃ m : Nat, parseLen (flipAt w j) = some (g, m) := by
  rcases hdon with ho | hl
  · obtain ⟨-, -, g, m, hfp, -⟩ := ho
    exact ⟨g, m, hfp⟩
  · obtain ⟨-, g, m, -, hfp⟩ := hl
    exact ⟨g, m, hfp⟩

/-- A `10`-headed string never parses to the F form: its parse is either a
negation root or nothing. The LOCAL certificate's kill at the 1-headed
child (composed from parseLenF's own equations; the landed module has no
1-headed parse-shape lemma). -/
theorem parseLen_head1_10_absurd {b2 : Bool} {w0 : List Bool}
    (h : parseLen (true :: false :: b2 :: w0) = some (Form.fls, 2)) : False := by
  have h' : parseLenF (List.length (b2 :: w0) + 1 + 1) (true :: false :: b2 :: w0)
      = some (Form.fls, 2) := h
  simp only [parseLenF] at h'
  cases hc : parseLenF (List.length (b2 :: w0) + 1) (b2 :: w0) with
  | none => simp only [hc] at h'; simp at h'
  | some q =>
      obtain ⟨gg, mm⟩ := q
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h'
      simp at h'

/-! ### §1 THE NOT-STEP'S B-ENGINE: the child's odd donation IS the flipped
parent's acceptance at offset 2 (the direct half of the parity swap). -/

theorem not_step_donation (w rest : List Bool) (j : Nat) (f' : Form) (k' : Nat)
    (hj : j < w.length)
    (h' : parseLen (flipAt w j) = some (f', k'))
    (hs : satF (Form.neg f') = true) :
    satOfBits (flipAt (([true, false] : List Bool) ++ w ++ rest) (2 + j)) = true := by
  rw [flipAt_10_split w rest j hj]
  have hprs : parseLen (flipAt w j ++ rest) = some (f', k') :=
    parseLen_append (flipAt w j) f' k' h' rest
  have hp := parseLen_commit_neg (flipAt w j ++ rest) f' k' hprs
  have heq := satOfBits_eq_satF (([true, false] : List Bool) ++ flipAt w j ++ rest)
    (Form.neg f') (k' + 2) hp
  rw [heq, hs]

/-! ### §2 THE PARITY SWAP, landed as tag bookkeeping (M4's consumption) -/

/-- **The parity swap, odd side onto the parent's EVEN tag**: from the
child's odd donation the not-rooted parent's EVEN donation exists at offset
2, IF the flipped child's re-parse is exact-fit (k' = w.length). The
not-step's analogue of Run 1099's finding (b): the LANDING needs the exact
fit; the Carried conclusion does not. -/
theorem donSwap_odd_even (w : List Bool) (j : Nat) (f' : Form) (k' : Nat)
    (hj : j < w.length) (h' : parseLen (flipAt w j) = some (f', k'))
    (hk' : k' = w.length) (hd : DonOdd w j) :
    DonEven (([true, false] : List Bool) ++ w) (2 + j) := by
  obtain ⟨hjb, -, f'', k'', hp'', hs''⟩ := hd
  rw [h'] at hp''
  simp only [Option.some.injEq, Prod.mk.injEq] at hp''
  obtain ⟨hfe, hke⟩ := hp''
  subst hfe
  subst hke
  refine ⟨?_, ?_, ?_⟩
  · have hlen : (([true, false] : List Bool) ++ w).length = 2 + w.length := by
      rw [List.length_append]; rfl
    have := hj
    have := hlen
    omega
  · have h := not_step_donation w [] j f' k' hj h' hs''
    rw [List.append_nil] at h
    exact h
  · refine ⟨Form.neg f', ?_, ?_⟩
    · have hL : (flipAt (([true, false] : List Bool) ++ w) (2 + j)).length
          = k' + 2 := by
        rw [flipAt_length]
        have h2 : (([true, false] : List Bool) ++ w).length = 2 + w.length := by
          rw [List.length_append]; rfl
        rw [h2, hk']
        omega
      rw [hL, flipAt_10_split_exact w j hj]
      exact parseLen_commit_neg (flipAt w j) f' k' h'
    · exact hs''

/-- **The parity swap, even side onto the parent's ODD tag**: from the
child's even donation the not-rooted parent's ODD donation exists at offset
2, IF the flipped child's re-parse is ALSO a non-tautology (hnt). The tower
machinery supplies the double-negation status in the ODD certificate's
status conjunct: satF (neg (neg f')) = satF f' through the banked two-step
instance tableEq_neg_neg of the tower-parity law (evalF_tower_parity is its
general engine). swapEvenOdd_counter shows hnt is NECESSARY. -/
theorem donSwap_even_odd (w rest : List Bool) (j : Nat) (f' : Form) (k' : Nat)
    (hj : j < w.length) (h' : parseLen (flipAt w j) = some (f', k'))
    (hnt : satF (Form.neg f') = true) (hd : DonEven w j) :
    DonOdd (([true, false] : List Bool) ++ w ++ rest) (2 + j) := by
  obtain ⟨hjb, h2e, hex⟩ := hd
  obtain ⟨fe, hpe, hse⟩ := hex
  rw [h'] at hpe
  simp only [Option.some.injEq, Prod.mk.injEq] at hpe
  obtain ⟨hfe, hke⟩ := hpe
  subst hfe
  have hsw : satF (Form.neg (Form.neg f')) = satF f' :=
    satF_of_tableEq (tableEq_neg_neg f')
  refine ⟨?_, ?_, ?_⟩
  · have hlen : (([true, false] : List Bool) ++ w ++ rest).length
        = 2 + w.length + rest.length := by
      rw [List.length_append, List.length_append]; rfl
    have := hj
    have := hlen
    omega
  · rw [flipAt_10_split w rest j hj]
    have hprs : parseLen (flipAt w j ++ rest) = some (f', k') :=
      parseLen_append (flipAt w j) f' k' h' rest
    have hp := parseLen_commit_neg (flipAt w j ++ rest) f' k' hprs
    have heq := satOfBits_eq_satF (([true, false] : List Bool) ++ flipAt w j ++ rest)
      (Form.neg f') (k' + 2) hp
    rw [heq, hnt]
  · refine ⟨Form.neg f', k' + 2, ?_, ?_⟩
    · rw [flipAt_10_split w rest j hj]
      exact parseLen_commit_neg (flipAt w j ++ rest) f' k'
        (parseLen_append (flipAt w j) f' k' h' rest)
    · rw [hsw]
      exact hse

/-! ### §3 THE SWAP'S EVEN TO ODD DIRECTION IS CONDITIONAL (the kernel
refinement of the spec's loop-5 line): the parent's ODD tag needs BOTH
status bits of the flipped re-parse - SAT for the status conjunct via the
tower parity, AND non-tautology for the acceptance conjunct. The even
donation gives only the first. Counterinstance, decided: the span 0000
carries an even donation at 0 (its flip re-parses to the exact-fit SAT form
neg F), yet the not-rooted parent's odd tag at offset 2 fails - the flipped
parent re-parses to neg (neg F), which is REJECTED. -/

theorem swapEvenOdd_counter_even :
    DonEven ([false, false, false, false] : List Bool) 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · rfl
  · refine ⟨Form.neg Form.fls, ?_, ?_⟩
    · rfl
    · rfl

theorem swapEvenOdd_counter_not :
    ¬ DonOdd (([true, false] : List Bool) ++ [false, false, false, false]) 2 := by
  intro h
  obtain ⟨-, h2, -⟩ := h
  have hf : satOfBits
      (flipAt (([true, false] : List Bool) ++ [false, false, false, false]) 2)
    = false := by rfl
  rw [hf] at h2
  exact Bool.noConfusion h2

/-- The kernel-verified counterinstance, as a conjunction. -/
theorem swapEvenOdd_counter :
    DonEven ([false, false, false, false] : List Bool) 0 ∧
    ¬ DonOdd (([true, false] : List Bool) ++ [false, false, false, false]) 2 :=
  ⟨swapEvenOdd_counter_even, swapEvenOdd_counter_not⟩

/-! ### §4 THE WITNESS-A SELECTION (the kit witness or the trailing U1,
with every collision dissolved by the donation's own certificate). -/

/-- **The not-step's first witness**: under M2's scope condition the
not-rooted accepted carrier has a non-contrastive position OTHER than the
donation's offset 2 + j. The selection, per child head:
 - 1-headed child: the kit witness U3 at 2; the j = 0 collision is routed by
   the scope condition (trailing slack, or the scope's own j != 0 disjunct,
   or the child's second bit 0: there the ODD certificate's acceptance
   conjunct dies because the flip re-parses to F (satF F = false), and the
   LOCAL certificate's parse identification dies because a 1-headed span
   never parses to a closed small form). No trailing corner at j = 0 (the
   last trailing position is at offset 4+).
 - 01-headed child: the kit witness U4 at 3; the j = 1 collision is
   dissolved by the certificate (the flip re-parses to F: the ODD
   certificate's acceptance conjunct dies, and the LOCAL certificate's
   parse identification dies against the closed var-atom parse).
 - 00-headed child: the child consumes 2, so k = 2 exactly and the parent is
   never exact-fit over a 3+-bit child: the trailing U1 is available, with
   the corner (the donation on the last trailing position) routed to U8.
Bookkeeping over the LANDED pieces: u1_trailing, nc_not_root_first,
nc_not_f_var, nc_not_f_coalesce, parseLen_commit_fls, parseLen_commit_va,
and the none-parses. -/
theorem not_step_witness (w rest : List Bool) (j : Nat) (f : Form) (k : Nat)
    (h1 : parseLen w = some (f, k))
    (hj : j < w.length)
    (hacc : satOfBits (([true, false] : List Bool) ++ w ++ rest) = true)
    (hscope : k + 2 < (([true, false] : List Bool) ++ w ++ rest).length
      ∨ j ≠ 0 ∨ w[1]! = false)
    (hdon : DonOdd w j ∨ DonLocal w j) :
    ∃ p : Nat, p < (([true, false] : List Bool) ++ w ++ rest).length ∧
      p ≠ 2 + j ∧
      contrastiveAt (([true, false] : List Bool) ++ w ++ rest) p = false := by
  have hflip : ∃ g : Form, ∃ m : Nat, parseLen (flipAt w j) = some (g, m) :=
    hflip_cert hdon
  have hlen : (([true, false] : List Bool) ++ w ++ rest).length
      = 2 + w.length + rest.length := by
    rw [List.length_append, List.length_append]; rfl
  have hprs : parseLen (w ++ rest) = some (f, k) := parseLen_append w f k h1 rest
  have hs : parseLen (([true, false] : List Bool) ++ w ++ rest)
      = some (Form.neg f, k + 2) := parseLen_commit_neg (w ++ rest) f k hprs
  have haccF : satF (Form.neg f) = true := by
    have heq := satOfBits_eq_satF (([true, false] : List Bool) ++ w ++ rest)
      (Form.neg f) (k + 2) hs
    rw [← heq]; exact hacc
  have hu1 : ∀ p : Nat, k + 2 ≤ p →
      p < (([true, false] : List Bool) ++ w ++ rest).length →
      contrastiveAt (([true, false] : List Bool) ++ w ++ rest) p = false := by
    intro p hL hp
    have hu := u1_trailing (([true, false] : List Bool) ++ w ++ rest)
      (Form.neg f) (k + 2) p hs hp hL
    simp only [contrastiveAt, hu, hacc, Bool.not_true]
  rcases w with _ | ⟨b0, w1⟩
  · exact absurd hj (Nat.not_lt_zero j)
  · rcases w1 with _ | ⟨b1, w2⟩
    · -- w = b0 :: []: the donation sits at the child's only position,
      -- whose flip is a single bit and parses to none: both kinds die.
      have hj1 : j < 1 := hj
      obtain ⟨g, m, hfp⟩ := hflip
      rw [show j = 0 from by omega] at hfp
      cases b0
      · rw [show flipAt ([false] : List Bool) 0 = [true] from rfl,
          show parseLen ([true] : List Bool) = none from rfl] at hfp
        simp at hfp
      · rw [show flipAt ([true] : List Bool) 0 = [false] from rfl,
          show parseLen ([false] : List Bool) = none from rfl] at hfp
        simp at hfp
    · rcases w2 with _ | ⟨b2, w0⟩
      · -- w = b0 :: b1 :: []: only the 00 child parses, and both its flips
        -- re-parse to none: both kinds die.
        have hj2 : j < 2 := hj
        cases b0 <;> cases b1
        · obtain ⟨g, m, hfp⟩ := hflip
          rcases (by omega : j = 0 ∨ j = 1) with hje | hje
          · rw [hje] at hfp
            rw [show flipAt ([false, false] : List Bool) 0 = [true, false] from rfl,
              show parseLen ([true, false] : List Bool) = none from rfl] at hfp
            simp at hfp
          · rw [hje] at hfp
            rw [show flipAt ([false, false] : List Bool) 1 = [false, true] from rfl,
              show parseLen ([false, true] : List Bool) = none from rfl] at hfp
            simp at hfp
        · rw [show parseLen ([false, true] : List Bool) = none from rfl] at h1
          simp at h1
        · rw [show parseLen ([true, false] : List Bool) = none from rfl] at h1
          simp at h1
        · rw [show parseLen ([true, true] : List Bool) = none from rfl] at h1
          simp at h1
      · -- w.length ≥ 3: w = b0 :: b1 :: b2 :: w0
        have hwl : (b0 :: b1 :: b2 :: w0).length = w0.length + 3 := rfl
        cases b0 with
        | true =>
            -- HEAD-1: the kit witness U3 at 2; the j = 0 collision is
            -- routed by the scope condition.
            by_cases hjz : j = 0
            · rcases hscope with hsl | hj0 | hb1
              · -- trailing slack: the trailing witness, distinct from 2
                refine ⟨4 + w0.length + rest.length, ?_, ?_, ?_⟩
                · have := hlen; have := hwl; omega
                · have := hlen; have := hj; have := hwl; omega
                · exact hu1 _ (by have := hsl; have := hlen; have := hwl; omega)
                    (by have := hlen; have := hwl; omega)
              · exact absurd hjz hj0
              · -- the child's second bit is 0: both donation kinds die
                -- through their own certificates.
                cases b1 with
                | true => exact Bool.noConfusion hb1
                | false =>
                    rcases hdon with ho | hl
                    · -- the ODD certificate's acceptance conjunct dies:
                      -- the flip re-parses to F, whose satOfBits is false.
                      obtain ⟨-, haccb, g, m, hfp, hsf⟩ := ho
                      rw [show j = 0 from hjz] at hfp haccb
                      rw [show flipAt (true :: false :: b2 :: w0) 0
                          = false :: false :: b2 :: w0 from rfl] at hfp
                      have hp2 : parseLen (false :: false :: b2 :: w0)
                          = some (g, m) := hfp
                      rw [parseLen_commit_fls (b2 :: w0)] at hp2
                      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
                      have heq : satOfBits (flipAt (true :: false :: b2 :: w0) 0)
                          = satF Form.fls := by
                        have h0 := satOfBits_eq_satF
                          (flipAt (true :: false :: b2 :: w0) 0) g m hfp
                        rw [h0, hp2.1.symm]
                      rw [heq] at haccb
                      have hf : satF Form.fls = false := by rfl
                      rw [hf] at haccb
                      exact Bool.noConfusion haccb
                    · -- the LOCAL certificate's parse identification dies:
                      -- a 1-headed span never parses to a closed small form.
                      obtain ⟨-, fe, ke, hp0, hp1⟩ := hl
                      rw [show j = 0 from hjz] at hp1
                      rw [show flipAt (true :: false :: b2 :: w0) 0
                          = false :: false :: b2 :: w0 from rfl] at hp1
                      rw [parseLen_commit_fls (b2 :: w0)] at hp1
                      simp only [Option.some.injEq, Prod.mk.injEq] at hp1
                      obtain ⟨hfeq, hkeq⟩ := hp1
                      subst hfeq
                      subst hkeq
                      exact (parseLen_head1_10_absurd hp0).elim
            · -- j ≥ 1: the kit witness U3 at 2, distinct from the donation
              refine ⟨2, ?_, ?_, ?_⟩
              · have := hlen; have := hj; have := hwl; omega
              · intro hh
                have := hjz; have := hj; have := hwl; omega
              · exact nc_not_root_first
                  ((([true, false] : List Bool) ++ (true :: b1 :: b2 :: w0)) ++ rest)
                  (by have := hlen; have := hwl; omega) rfl rfl rfl
        | false =>
            cases b1 with
            | true =>
                -- HEAD-01: the kit witness U4 at 3; the j = 1 collision is
                -- dissolved by the certificate (the flip re-parses to F).
                by_cases hj1c : j = 1
                · rcases hdon with ho | hl
                  · obtain ⟨-, haccb, g, m, hfp, hsf⟩ := ho
                    rw [show j = 1 from hj1c] at hfp haccb
                    rw [show flipAt (false :: true :: b2 :: w0) 1
                        = false :: false :: b2 :: w0 from rfl] at hfp
                    have hp2 : parseLen (false :: false :: b2 :: w0)
                        = some (g, m) := hfp
                    rw [parseLen_commit_fls (b2 :: w0)] at hp2
                    simp only [Option.some.injEq, Prod.mk.injEq] at hp2
                    have heq : satOfBits (flipAt (false :: true :: b2 :: w0) 1)
                        = satF Form.fls := by
                      have h0 := satOfBits_eq_satF
                        (flipAt (false :: true :: b2 :: w0) 1) g m hfp
                      rw [h0, hp2.1.symm]
                    rw [heq] at haccb
                    have hf : satF Form.fls = false := by rfl
                    rw [hf] at haccb
                    exact Bool.noConfusion haccb
                  · obtain ⟨-, fe, ke, hp0, hp1⟩ := hl
                    rw [show j = 1 from hj1c] at hp1
                    rw [show flipAt (false :: true :: b2 :: w0) 1
                        = false :: false :: b2 :: w0 from rfl] at hp1
                    rw [parseLen_commit_fls (b2 :: w0)] at hp1
                    simp only [Option.some.injEq, Prod.mk.injEq] at hp1
                    obtain ⟨hfeq, hkeq⟩ := hp1
                    subst hfeq
                    subst hkeq
                    cases b2
                    · have h2c : parseLen (false :: true :: false :: w0)
                        = some (Form.va, 3) := parseLen_commit_va w0
                      rw [hp0] at h2c
                      simp at h2c
                    · have h2c : parseLen (false :: true :: true :: w0)
                        = some (Form.vb, 3) := parseLen_commit_vb w0
                      rw [hp0] at h2c
                      simp at h2c
                · -- j ≠ 1: the kit witness U4 at 3, distinct from the
                  -- donation (j = 0 gives offset 2; j ≥ 2 offset ≥ 4)
                  refine ⟨3, ?_, ?_, ?_⟩
                  · have := hlen; have := hj; have := hwl; omega
                  · intro hh
                    have hjne : j ≠ 1 := hj1c
                    have := hj; have := hwl; omega
                  · exact nc_not_f_var
                      ((([true, false] : List Bool) ++ (false :: true :: b2 :: w0))
                        ++ rest)
                      (by have := hlen; have := hwl; omega) rfl rfl rfl rfl
            | false =>
                -- HEAD-00: the child consumes 2, so k = 2 exactly and the
                -- trailing U1 is available, with the corner (the donation
                -- on the last trailing position) routed to U8.
                have hpk : k = 2 := by
                  rw [parseLen_commit_fls (b2 :: w0)] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  exact h1.2.symm
                by_cases hbp : 2 + j = 4 + w0.length + rest.length
                · -- the corner: the kit witness U8 at 3, distinct
                  refine ⟨3, ?_, ?_, ?_⟩
                  · have := hlen; have := hj; have := hwl; omega
                  · have := hbp; have := hlen; have := hj; have := hwl; omega
                  · exact nc_not_f_coalesce
                      ((([true, false] : List Bool) ++ (false :: false :: b2 :: w0))
                        ++ rest)
                      (by have := hlen; have := hwl; omega) rfl rfl rfl rfl
                · -- the trailing witness
                  refine ⟨4 + w0.length + rest.length, ?_, ?_, ?_⟩
                  · have := hlen; have := hwl; omega
                  · have := hbp; have := hlen; have := hj; have := hwl; omega
                  · exact hu1 _ (by rw [hpk]; omega)
                      (by have := hlen; have := hwl; omega)

/-! ### §5 THE M2 LEMMA: THE NOT-STEP ASSEMBLY (Run 1082's row SEAM-M2) -/

/-- **M2, the not-step assembly**: from the first child's odd or local
donation, the not-rooted accepted carrier is carried - the kit-or-trailing
witness (`not_step_witness`) plus the donation at offset 2 (the odd branch
through `not_step_donation`, the parity-swap direct half; the local branch
through the LANDED `pnot_flip`). The scope condition `hscope` is M2's
honest boundary: it excludes exactly the case (exact-fit parent, no
trailing slack, donation at the child's first position, child 11-headed)
where the two witnesses collide and the hypotheses alone cannot produce a
second one. Bookkeeping over the LANDED pieces; no new proof content. -/
theorem carried_not_step (w rest : List Bool) (j : Nat) (f : Form) (k : Nat)
    (h1 : parseLen w = some (f, k))
    (hacc : satOfBits (([true, false] : List Bool) ++ w ++ rest) = true)
    (hscope : k + 2 < (([true, false] : List Bool) ++ w ++ rest).length
      ∨ j ≠ 0 ∨ w[1]! = false)
    (hdon : DonOdd w j ∨ DonLocal w j) :
    Carried (([true, false] : List Bool) ++ w ++ rest) := by
  have hj : j < w.length := by
    rcases hdon with ho | hl
    · exact ho.1
    · exact hl.1
  rcases hdon with hod | hol
  · -- THE ODD BRANCH: the donation's own certificate is the flipped
    -- parent's acceptance at offset 2 (the parity swap's direct half).
    obtain ⟨hjb, haccb, f', k', hfp, hsf⟩ := hod
    have hB := not_step_donation w rest j f' k' hj hfp hsf
    obtain ⟨p, hplen, hpne, hpnc⟩ :=
      not_step_witness w rest j f k h1 hj hacc hscope
        (Or.inl ⟨hjb, haccb, f', k', hfp, hsf⟩)
    refine ⟨p, 2 + j, hplen, ?_, hpne, hpnc, ?_⟩
    · have hlen : (([true, false] : List Bool) ++ w ++ rest).length
          = 2 + w.length + rest.length := by
        rw [List.length_append, List.length_append]; rfl
      have := hj; omega
    · simp only [contrastiveAt, hB, Bool.not_true]
  · -- THE LOCAL BRANCH: the landed P-not propagates the parent's value.
    obtain ⟨hjl, fe, ke, hp0, hp1⟩ := hol
    have hfik : f = fe ∧ k = ke := by
      have h2c : parseLen w = some (fe, ke) := hp0
      rw [h1] at h2c
      simp only [Option.some.injEq, Prod.mk.injEq] at h2c
      exact h2c
    obtain ⟨hfe, hke⟩ := hfik
    have htab : tableEq f fe := by rw [hfe]; exact tableEq_refl fe
    have hB : satOfBits (flipAt (([true, false] : List Bool) ++ w ++ rest) (2 + j))
        = true := by
      rw [flipAt_10_split w rest j hj]
      have hp := pnot_flip w (flipAt w j) rest f fe k ke h1 hp1 htab
      rw [hp, hacc]
    obtain ⟨p, hplen, hpne, hpnc⟩ :=
      not_step_witness w rest j f k h1 hj hacc hscope
        (Or.inr ⟨hjl, fe, ke, hp0, hp1⟩)
    refine ⟨p, 2 + j, hplen, ?_, hpne, hpnc, ?_⟩
    · have hlen : (([true, false] : List Bool) ++ w ++ rest).length
          = 2 + w.length + rest.length := by
        rw [List.length_append, List.length_append]; rfl
      have := hj; omega
    · simp only [contrastiveAt, hB, Bool.not_true]

/-! ### §6 THE END-TO-END INSTANCES (the assembly firing, kernel-verified) -/

/-- The odd branch, end to end: the not-rooted carrier over the span 0000
with the child's odd donation at 1 (the flip re-parses to the var atom, a
non-tautology): witnesses 6 (trailing) and 3 (the donation). -/
theorem m2_instance :
    Carried (([true, false] : List Bool) ++ [false, false, false, false] ++ []) := by
  refine carried_not_step [false, false, false, false] [] 1 Form.fls 2 ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · exact Or.inr (Or.inl (by decide))
  · refine Or.inl ⟨by decide, rfl, ?_⟩
    exact ⟨Form.va, 3, rfl, rfl⟩

/-- The local branch, end to end: the not-rooted carrier over the span
010000 with the child's local donation at 4 (the flip is past the child's
consumed span, so the parse is untouched): witnesses 3 (U4) and 6 (the
donation), the LANDED pnot_flip propagating. -/
theorem m2_instance_local :
    Carried (([true, false] : List Bool)
      ++ [false, true, false, false, false, false] ++ []) := by
  refine carried_not_step [false, true, false, false, false, false] [] 4 Form.va 3
    ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · exact Or.inr (Or.inl (by decide))
  · refine Or.inr ⟨by decide, ?_⟩
    exact ⟨Form.va, 3, rfl, rfl⟩

/-! ### §7 THE SEAMZ EXTENSION (Run 1099's finding, extended to M2: the
frontier's odd holds ONLY at 0; M2's not-step consumes the odd-at-0
donation and cannot consume an odd-at-1 donation) -/

/-- M2's B-engine fires at the frontier's odd-at-0 donation: the flipped
not-parent's position 2 is ACCEPTED even though the unflipped not-parent
over seamZ is rejected (the donation certificate is self-contained). -/
theorem seamZ_m2_b_engine :
    satOfBits (flipAt (([true, false] : List Bool) ++ seamZ) 2) = true := by
  have h := not_step_donation seamZ [] 0 Form.vb 3 (by decide)
    seamZ_flip0_parse (by rfl)
  rw [List.append_nil] at h
  simp only [Nat.add_zero] at h
  exact h

/-- The flipped not-parent over seamZ re-parses to neg vb at 5 (the parity
swap's composition context at the frontier). -/
theorem seamZ_m2_parent_flip_parse :
    parseLen (flipAt (([true, false] : List Bool) ++ seamZ) 2)
      = some (Form.neg Form.vb, 5) := by
  have hcore := flipAt_10_split seamZ [] 0 (by decide)
  rw [List.append_nil] at hcore
  simp only [Nat.add_zero] at hcore
  rw [hcore]
  exact parseLen_commit_neg (flipAt seamZ 0 ++ []) Form.vb 3
    (by rw [List.append_nil]; exact seamZ_flip0_parse)

/-- THE PARITY SWAP'S ODD-SIDE LANDING AT THE FRONTIER: the child's
odd-at-0 donation yields the not-parent's ODD tag at offset 2, through the
double negation (the tower law's banked two-step instance: satF (neg (neg
vb)) = satF vb = true). The frontier's even-side landing does NOT hold
(seamZ_m2_not_parent_even): the re-parse vb consumes 3, so the not-parent's
flipped re-parse consumes 5, not the parent's 11 - the not-step's analogue
of Run 1099's finding (b), kernel-verified at the frontier. -/
theorem seamZ_m2_parent_odd : DonOdd (([true, false] : List Bool) ++ seamZ) 2 := by
  refine ⟨by decide, seamZ_m2_b_engine, ?_⟩
  refine ⟨Form.neg Form.vb, 5, seamZ_m2_parent_flip_parse, ?_⟩
  rw [satF_of_tableEq (tableEq_neg_neg Form.vb)]
  rfl

/-- The frontier's odd-side landing wraps into the mint's tag. -/
theorem seamZ_m2_parent_tag : DonTag (([true, false] : List Bool) ++ seamZ) 2 :=
  DonTag.odd seamZ_m2_parent_odd

/-- The not-step's even-side landing fails at the frontier's odd-at-0
donation: the flipped re-parse consumes 5, not the parent's 11 (the exact
fit k' = w.length that donSwap_odd_even's landing needs is 3 = 9 = false). -/
theorem seamZ_m2_not_parent_even :
    ¬ DonEven (([true, false] : List Bool) ++ seamZ) 2 := by
  intro h
  obtain ⟨-, -, ⟨f'', hp'', -⟩⟩ := h
  rw [seamZ_m2_parent_flip_parse] at hp''
  simp only [Option.some.injEq, Prod.mk.injEq] at hp''
  obtain ⟨-, hlen''⟩ := hp''
  rw [flipAt_length] at hlen''
  have hsl : (([true, false] : List Bool) ++ seamZ).length = 11 := by rfl
  rw [hsl] at hlen''
  exact absurd hlen'' (by decide)

/-- The not-parent over seamZ as child is REJECTED (the child
O(neg F, F) is a tautology, so its negation is unsatisfiable): M2's
acceptance hypothesis is unsatisfiable at the seamZ child, so the not-step's
Carried conclusion is vacuous there - the frontier exercises M2 through the
donation engine and the tag landings, not through a carried not-parent. -/
theorem seamZ_m2_notparent_rejected :
    satOfBits (([true, false] : List Bool) ++ seamZ) = false := by rfl

theorem seamZ_m2_notstep_vacuous
    (h : satOfBits (([true, false] : List Bool) ++ seamZ) = true) :
    Carried (([true, false] : List Bool) ++ seamZ) := by
  rw [seamZ_m2_notparent_rejected] at h
  exact Bool.noConfusion h

/-- CONSISTENT WITH RUN 1099'S REFUTATION: the not-step cannot consume an
odd-at-1 seamZ donation - the kernel-verified refutation (seamZ_not_odd_1,
landed in SeamDonTagM1) is re-stated here as M2's consumption boundary. -/
theorem seamZ_m2_no_odd_1 : ¬ DonOdd seamZ 1 := seamZ_not_odd_1

end SeamCov
