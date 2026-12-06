import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.Block5q
import LeanReceipts.B5QFalsifierW3
import LeanReceipts.B5QProbeW3Run
import LeanReceipts.B5QW2Gate62

/-!
# B5QDatumW2Run — THE w = 2 FRAGMENT GATE, CLOSED (the falsifier's residual)

The w = 3 fragment-level gate is BANKED FALSE (B5QProbeW3Run: probeW3_refuted,
the counterexhibit). The named residual was the w = 2 fragment-level question
(DatumW2 = MisclassAtPF cert6s2 2 2 6 p6, B5QFalsifierW3). VERDICT, decided on
paper first (a brute force over all 266 syntactic support-<=2 gates: zero
gate62_off violations; zero dodge-triples over the 34 achievable 6-point
signatures): DATUMW2 IS TRUE. The projection route: every cert-correct
support-2 width-6 fragment pair must fire at pt6_2 (defPairF3's defeats3 +
the banked label true there), but no 2-wire gate can fire at pt6_2 while
staying silent at the three OFF points (gate62_off's collision table) — so
the pair ERRS at p6.

HONEST CONSUMPTION LEDGER: this proof consumes NO WindowLift, NO ProdDodgeFree,
NO census class, NO census-product scan — the window-lift transfer stays
precisely named and is consumed NOWHERE at the (6,2) window; the rung-s
restriction is inert (the datum is proven for EVERY rung s). The Route B step
at the (6,2) window consequently closes unconditionally from hcert1 alone.
The falsifier's negative is a FILTER: this maps the width boundary only.
NO P VS NP CLAIM anywhere.
-/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- **THE W = 2 FALSIFIER'S CONDITION** (the refutable form at the datum's OWN
support — the exact mirror of FalsifierW3 with the widening removed). -/
def FalsifierW2 : Prop :=
  Exists (fun g : MidRich => Exists (fun rest : Ac0Rich =>
    And (richSize rest = 2)
    (And (richSupportW (pairCirc g rest) 2)
    (And (richWidth 6 (pairCirc g rest))
    (And (B5F.defPairF3 cert6s2 2 g rest)
         (Eq (evalRich (pairCirc g rest) p6) (satOfBits p6)))))))

/-- **THE REFUTATION BRIDGE (PROVEN, constructive):** a w = 2 falsifier
refutes the datum (the witness plugs into MisclassAtPF's own universal
quantifier). -/
theorem falsifierW2_refutes : FalsifierW2 → ¬ DatumW2 := by
  rintro ⟨g, rest, hsize, hsupp, hwidth, hF, hcorrect⟩ hM
  exact hM g rest hsize hsupp hwidth hF hcorrect

/-- The cert's membership → the getD normal form (the five literal points). -/
theorem cert6s2_getD_of_mem {a : List Bool} (ha : a ∈ cert6s2) :
    ∃ t, t < 5 ∧ cert6s2.getD t [] = a := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨0, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨1, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨2, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨3, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨4, by norm_num, rfl⟩
  exact absurd ha List.not_mem_nil

/-- The banked labels at the entering cert, concrete (the certLab6 bridge). -/
theorem lab6_0 : satOfBits (cert6s2.getD 0 []) = true := by
  rw [← certLab6_at 0 (by norm_num)]; rfl

theorem lab6_1 : satOfBits (cert6s2.getD 1 []) = false := by
  rw [← certLab6_at 1 (by norm_num)]; rfl

theorem lab6_2 : satOfBits (cert6s2.getD 2 []) = true := by
  rw [← certLab6_at 2 (by norm_num)]; rfl

theorem lab6_3 : satOfBits (cert6s2.getD 3 []) = false := by
  rw [← certLab6_at 3 (by norm_num)]; rfl

theorem lab6_4 : satOfBits (cert6s2.getD 4 []) = true := by
  rw [← certLab6_at 4 (by norm_num)]; rfl

/-- **THE MAIN DATUM (PROVEN, rung-uniform):** every cert-correct support-2
width-6 fragment pair errs at the entering point p6, at EVERY rung s. The
projection route: pt6_2 must fire (defPairF3's defeats3 + lab6_2), the firing
splits over the pair's gates (pairFires), and each gate with at most two wires
cannot fire at pt6_2 while silent at the three OFF points (gate62_off). The
richSize hypothesis is INERT here (named, not glossed: the argument never
reads it). -/
theorem datumW2_all_rungs : ∀ s : Nat, MisclassAtPF cert6s2 s 2 6 p6 := by
  intro s g rest _hsize hsupp hwidth hF hcontra
  rw [p6_off] at hcontra
  obtain ⟨rs⟩ := rest
  -- the pair's eval, split per gate (the head + the rest's gate list)
  have hpairSil (a : List Bool)
      (h : (midEvalR g a || evalRich (Ac0Rich.mk rs) a) = false) :
      midEvalR g a = false ∧ rs.any (fun gg => midEvalR gg a) = false := by
    have h' := pairSilent g (Ac0Rich.mk rs) a h
    refine ⟨h'.1, ?_⟩
    exact h'.2
  have hpairFire (a : List Bool)
      (h : (midEvalR g a || evalRich (Ac0Rich.mk rs) a) = true) :
      midEvalR g a = true ∨ rs.any (fun gg => midEvalR gg a) = true := by
    obtain h1 | h2 := pairFires g (Ac0Rich.mk rs) a h
    · exact Or.inl h1
    · exact Or.inr h2
  -- silence at p6 (the falsifier's dodge half)
  obtain ⟨hgP, hrP⟩ :=
    hpairSil p6 (by rw [← B5F.evalRich_pairCirc]; exact hcontra)
  -- silence at the two OFF cert points (defeats3 + the banked labels)
  have h1 := hF.2 _ (pt6_mem 1 (by norm_num))
  rw [lab6_1, show cert6s2.getD 1 [] = pt6_1 from rfl, B5F.evalRich_pairCirc] at h1
  obtain ⟨hg1, hr1⟩ := hpairSil pt6_1 h1
  have h3 := hF.2 _ (pt6_mem 3 (by norm_num))
  rw [lab6_3, show cert6s2.getD 3 [] = pt6_3 from rfl, B5F.evalRich_pairCirc] at h3
  obtain ⟨hg3, hr3⟩ := hpairSil pt6_3 h3
  -- firing at pt6_2 (defeats3 + the banked label true there)
  have h2 := hF.2 _ (pt6_mem 2 (by norm_num))
  rw [lab6_2, show cert6s2.getD 2 [] = pt6_2 from rfl, B5F.evalRich_pairCirc] at h2
  rcases hpairFire pt6_2 h2 with hfireG | hfireR
  · -- THE HEAD GATE fires at pt6_2: the projection kernel kills it
    have hgmem : g ∈ (pairCirc g (Ac0Rich.mk rs)).gates := by
      simp only [B5F.pairCirc, Ac0Rich.gates]
      exact List.mem_cons_self ..
    exact gate62_off g (hsupp g hgmem) (hwidth g hgmem) hfireG hg1 hg3 hgP
  · -- A REST GATE fires at pt6_2: the projection kernel kills it
    obtain ⟨g', hg'mem, hg'fire⟩ := List.any_eq_true.mp hfireR
    have hgmemp : g' ∈ (pairCirc g (Ac0Rich.mk rs)).gates := by
      simp only [B5F.pairCirc, Ac0Rich.gates]
      exact List.mem_cons_of_mem _ hg'mem
    exact gate62_off g' (hsupp g' hgmemp) (hwidth g' hgmemp) hg'fire
      (anyFalse_val (fun gg => midEvalR gg pt6_1) rs hr1 g' hg'mem)
      (anyFalse_val (fun gg => midEvalR gg pt6_3) rs hr3 g' hg'mem)
      (anyFalse_val (fun gg => midEvalR gg p6) rs hrP g' hg'mem)

/-- **THE DATUM (the w = 2 fragment gate, UNCONDITIONAL).** -/
theorem datumW2 : DatumW2 := datumW2_all_rungs 2

/-- **THE NEGATIVE IS CLOSED:** no w = 2 falsifier exists — the dodge that the
w = 3 exhibit found is IMPOSSIBLE at the datum's own support. -/
theorem falsifierW2_refuted : ¬ FalsifierW2 := fun h => falsifierW2_refutes h datumW2

theorem p6_not_mem_cert6s2 : p6 ∉ cert6s2 := by decide

/-- **ROUTE B AT THE (6,2) WINDOW, UNCONDITIONAL:** the rung-1 invariant plus
the projection route's rung-1 misclassification — the window lifts hlift1 /
hlift2 and the product datum are consumed NOWHERE (the record's honest-load
naming, resolved at this window). -/
theorem routeB_win6_s2_uncond (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2) :
    B5F.CertInvAC0 2 2 6 (cert6s2 ++ [p6]) :=
  certInvAC0_extend_frag cert6s2 1 2 6 p6 hcert1 p6_not_mem_cert6s2 p6_len
    (datumW2_all_rungs 1)

theorem trackInvAC0_win6_s2_uncond (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2) :
    TrackInvAC0 2 :=
  ⟨2, 6, cert6s2 ++ [p6], routeB_win6_s2_uncond hcert1⟩

/-- **BOTH LEVELS DODGE-FREE AT w = 2:** the census-product level
(prodDodgeFree6s2_eval, the banked kernel-checked scan) and the fragment
level (datumW2, the projection route) AGREE — at w = 3 they diverge (the
banked gap-namers: the witness lives where no certified census-product scan
reaches). -/
theorem w2_levels_agree :
    ProdDodgeFree cert6s2 2 p6 censusClass6 restClass6s2 ∧ DatumW2 :=
  ⟨prodDodgeFree6s2_eval, datumW2⟩

/-- **THE WIDTH-BOUNDARY MAP, COMPLETE:** at the (6,2) window the fragment-level
boundary sits strictly BETWEEN w = 2 and w = 3 — the w = 2 gate HOLDS (the
datum), the w = 3 gate is REFUTED (the banked counterexhibit). -/
theorem widthBoundary62 : DatumW2 ∧ ¬ ProbeW3 :=
  ⟨datumW2, probeW3_refuted⟩

end B5Q
