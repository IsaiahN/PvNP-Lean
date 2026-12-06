import LeanReceipts.B5QDataDefsAll
import LeanReceipts.B5QFixRestSig
import LeanReceipts.B5QFixF6s2Err
import LeanReceipts.B5QFixF6s2Snd
import LeanReceipts.B5QFixF6s3ErrLF
import LeanReceipts.B5QFixF6s3SndLF
import LeanReceipts.B5QS2PortE
import LeanReceipts.B5QFixF6s3Val

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace B5Q

open B5F B5J B5L Step



/-! ### 4. THE WINDOW MACHINERY: the fragment misclassification and the step -/

/-- **THE PRODUCT DATUM (hypothesis-form at the general window):** every
cert-correct census-product pair errs at the pick. -/
def ProdDodgeFree (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (heads : List MidRich) (restClass : List Ac0Rich) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), g ∈ heads → rest ∈ restClass → richSize rest = s →
    B5F.defeats3 cert (pairCirc g rest) → evalRich (pairCirc g rest) p ≠ satOfBits p

/-- **THE WINDOW LIFT (hypothesis-form; the window's class datum):** every
fragment (F)-pair is FULLY functionally realized by a census-product pair —
equal on all width-n inputs. THE HONEST LOAD: the gate half is kernel-checked
over the finite syntactic domain (`census*_fun_complete`); the rest half is the
banked padding closure (the instrument's exact OR-function-level dedup,
intersection_correct.json's `exactness`); the transfer to the unbounded
fragment quantifier is NOT kernel-checked — precisely named, never glossed. -/
def WindowLift (cert : List (List Bool)) (s w n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
    richSupportW (pairCirc g rest) w → richWidth n (pairCirc g rest) →
    B5F.defPairF3 cert s g rest →
    ∃ (g' : MidRich) (rest' : Ac0Rich), g' ∈ heads ∧ rest' ∈ restClass ∧ richSize rest' = s ∧
      (∀ a : List Bool, a.length = n →
        evalRich (pairCirc g' rest') a = evalRich (pairCirc g rest) a)


-- WinComplete is supplied by ProbeMach (extracted there).

/-- **THE FRAGMENT MISCLASSIFICATION OBLIGATION** (the per-point form at the
support-w full-width fragment — exactly the load the fragment step consumes;
the fragment-mirror of B5L.MisclassAtP). -/
def MisclassAtPF (cert : List (List Bool)) (s w n : Nat) (p : List Bool) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
    richSupportW (pairCirc g rest) w → richWidth n (pairCirc g rest) →
    B5F.defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p

/-! #### the s = 1 rungs: THE BANKED NEGATIVES (the boundary case) -/

/-- **THE BANKED DODGING PAIR at n = 6 s = 1** (the instrument's
rep_dodging_pair: cert-correct on cert6s1 AND SILENT at the entering point
p6s1 — kernel-checked below; the misclassification obligation is NOT SUPPLIED
at the s = 1 rungs: 48 dodging cert-correct pairs at the census product). -/
def dodge6s1_head : MidRich := G2 0 2 (by omega) false false true false

def dodge6s1_rest : MidRich := G2 0 1 (by omega) false true false false

def dodge6s1_check : Bool :=
  cert6s1.all (fun a =>
    evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a) &&
  (evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 == satOfBits p6s1)

theorem dodge6s1_check_true : dodge6s1_check = true := by decide

theorem dodge6s1_supp :
    richSupportW (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) 2 := by
  intro g' hg'
  simp [Ac0Rich.gates, pairCirc] at hg'
  rcases hg' with rfl | rfl
  · simp [dodge6s1_head, G2] <;> omega
  · simp [dodge6s1_rest, G2] <;> omega

theorem dodge6s1_wid :
    richWidth 6 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) := by
  intro g' hg' i hi
  simp [Ac0Rich.gates, pairCirc] at hg'
  rcases hg' with rfl | rfl
  · simp [dodge6s1_head, G2] at hi
    omega
  · simp [dodge6s1_rest, G2] at hi
    omega


theorem dodge6s1_neg :
    richSize (Ac0Rich.mk [dodge6s1_rest]) = 1 ∧
    B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) ∧
    evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 ∧
    ¬ B5L.MisclassAtP cert6s1 1 p6s1 := by
  have hsplit : (cert6s1.all (fun a => evalRich (pairCirc dodge6s1_head
      (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)) = true ∧
    (evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 == satOfBits p6s1) = true :=
    Bool.and_eq_true_iff.mp dodge6s1_check_true
  have hd : B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) := by
    intro a ha
    exact beq_iff_eq.mp
      (B5L.all_extract (fun a => evalRich (pairCirc dodge6s1_head
        (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)
        cert6s1 hsplit.1 a ha)
  have hs : evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 :=
    beq_iff_eq.mp hsplit.2
  refine ⟨rfl, hd, hs, ?_⟩
  intro hM
  exact hM dodge6s1_head (Ac0Rich.mk [dodge6s1_rest]) rfl ⟨rfl, hd⟩ hs

/-- The banked negative is even IN the support-2 full-width fragment — the
fragment misclassification fails at the s = 1 rung (the boundary named). -/
theorem dodge6s1_neg_frag : ¬ MisclassAtPF cert6s1 1 2 6 p6s1 := by
  intro h
  exact absurd dodge6s1_neg.2.2.1
    (h dodge6s1_head (Ac0Rich.mk [dodge6s1_rest]) rfl dodge6s1_supp dodge6s1_wid
      ⟨rfl, dodge6s1_neg.2.1⟩)

/-- **THE BANKED DODGING PAIR at n = 8 s = 1** (the same exhibit form; 72
dodging cert-correct pairs at the census product). -/
def dodge8s1_head : MidRich := G2 0 2 (by omega) false false true false

def dodge8s1_rest : MidRich := G2 0 1 (by omega) false true false false

def dodge8s1_check : Bool :=
  cert8s1.all (fun a =>
    evalRich (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) a == satOfBits a) &&
  (evalRich (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) p8s1 == satOfBits p8s1)

theorem dodge8s1_check_true : dodge8s1_check = true := by decide

theorem dodge8s1_supp :
    richSupportW (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) 2 := by
  intro g' hg'
  simp [Ac0Rich.gates, pairCirc] at hg'
  rcases hg' with rfl | rfl
  · simp [dodge8s1_head, G2] <;> omega
  · simp [dodge8s1_rest, G2] <;> omega

theorem dodge8s1_wid :
    richWidth 8 (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) := by
  intro g' hg' i hi
  simp [Ac0Rich.gates, pairCirc] at hg'
  rcases hg' with rfl | rfl
  · simp [dodge8s1_head, G2] at hi
    omega
  · simp [dodge8s1_rest, G2] at hi
    omega


theorem dodge8s1_neg :
    richSize (Ac0Rich.mk [dodge8s1_rest]) = 1 ∧
    B5F.defeats3 cert8s1 (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) ∧
    evalRich (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) p8s1 = satOfBits p8s1 ∧
    ¬ B5L.MisclassAtP cert8s1 1 p8s1 := by
  have hsplit : (cert8s1.all (fun a => evalRich (pairCirc dodge8s1_head
      (Ac0Rich.mk [dodge8s1_rest])) a == satOfBits a)) = true ∧
    (evalRich (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) p8s1 == satOfBits p8s1) = true :=
    Bool.and_eq_true_iff.mp dodge8s1_check_true
  have hd : B5F.defeats3 cert8s1 (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) := by
    intro a ha
    exact beq_iff_eq.mp
      (B5L.all_extract (fun a => evalRich (pairCirc dodge8s1_head
        (Ac0Rich.mk [dodge8s1_rest])) a == satOfBits a)
        cert8s1 hsplit.1 a ha)
  have hs : evalRich (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) p8s1 = satOfBits p8s1 :=
    beq_iff_eq.mp hsplit.2
  refine ⟨rfl, hd, hs, ?_⟩
  intro hM
  exact hM dodge8s1_head (Ac0Rich.mk [dodge8s1_rest]) rfl ⟨rfl, hd⟩ hs

theorem dodge8s1_neg_frag : ¬ MisclassAtPF cert8s1 1 2 8 p8s1 := by
  intro h
  exact absurd dodge8s1_neg.2.2.1
    (h dodge8s1_head (Ac0Rich.mk [dodge8s1_rest]) rfl dodge8s1_supp dodge8s1_wid
      ⟨rfl, dodge8s1_neg.2.1⟩)

/-- **THE DATUM'S CONSUMPTION (PROVEN):** the window's PRODUCT datum (dodge =
0 over the census product) + the window lift supply the fragment
misclassification AT EVERY RUNG r ≤ s the datum's rest class covers — the
absorbed-gate padding carries the smaller rungs' (F)-pairs to the datum's rung
(function-identically), and the pair's functional twin inside the census
product inherits the product datum. This is the corrected intersection's bank
consumed. -/
theorem misclassPF_of_padded_datum
    (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (heads : List MidRich) (restClass : List Ac0Rich)
    (c0 : MidRich) (hc0 : ∀ a, midEvalR c0 a = false)
    (hc0w : c0.wires.length ≤ w) (hc0width : ∀ i ∈ c0.wires, i < n)
    (hunif : ∀ a ∈ cert, a.length = n) (hplen : p.length = n)
    (hpoff : satOfBits p = false)
    (hprod : ProdDodgeFree cert s p heads restClass)
    (hlift : WindowLift cert s w n heads restClass) :
    ∀ r, r ≤ s → MisclassAtPF cert r w n p := by
  intro r hrle g rest hsize hsupp hwidth hF
  have hgs : rest.gates.length ≤ s := by
    have hlen : richSize rest = rest.gates.length := rfl
    omega
  have hsizePad : richSize (Ac0Rich.mk (padTo c0 rest.gates s)) = s :=
    richSize_padTo c0 rest.gates s hgs
  have hfunPad : ∀ a, evalRich (Ac0Rich.mk (padTo c0 rest.gates s)) a = evalRich rest a :=
    fun a => evalRich_padTo c0 hc0 rest.gates s a
  have hsuppPad : richSupportW (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) w := by
    intro gg hmem
    unfold padTo at hmem
    simp only [B5F.pairCirc, Ac0Rich.gates] at hmem
    rcases List.mem_cons.mp hmem with hge | hmem
    · exact hsupp gg (List.mem_cons.mpr (Or.inl hge))
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hsupp gg (List.mem_cons.mpr (Or.inr hmem))
    · rcases List.mem_replicate.mp hmem with ⟨_hne, he⟩
      subst he
      exact hc0w
  have hwidthPad : richWidth n (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) := by
    intro gg hmem i hi
    unfold padTo at hmem
    simp only [B5F.pairCirc, Ac0Rich.gates] at hmem
    rcases List.mem_cons.mp hmem with hge | hmem
    · exact hwidth gg (List.mem_cons.mpr (Or.inl hge)) i hi
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hwidth gg (List.mem_cons.mpr (Or.inr hmem)) i hi
    · rcases List.mem_replicate.mp hmem with ⟨_hne, he⟩
      subst he
      exact hc0width i hi
  have hFpad : B5F.defPairF3 cert s g (Ac0Rich.mk (padTo c0 rest.gates s)) :=
    ⟨hsizePad, fun a ha => by
      rw [B5F.evalRich_pairCirc, hfunPad a]
      exact hF.2 a ha⟩
  obtain ⟨g', rest', hg', hrest', hs', hfun⟩ :=
    hlift g (Ac0Rich.mk (padTo c0 rest.gates s)) hsizePad hsuppPad hwidthPad hFpad
  have hpair' : B5F.defPairF3 cert s g' rest' :=
    ⟨hs', fun a ha => by
      rw [hfun a (hunif a ha), B5F.evalRich_pairCirc, hfunPad a]
      exact hF.2 a ha⟩
  have hp' : evalRich (pairCirc g' rest') p ≠ satOfBits p :=
    hprod g' rest' hg' hrest' hs' hpair'.2
  have hpT : evalRich (pairCirc g' rest') p = true := by
    cases hh : evalRich (pairCirc g' rest') p with
    | false => rw [hh] at hp'; rw [hpoff] at hp'; simp at hp'
    | true => rfl
  have hgoT : evalRich (pairCirc g rest) p = true := by
    have h2 : evalRich (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) p = true := by
      rw [← hfun p hplen]
      exact hpT
    rw [B5F.evalRich_pairCirc] at h2
    rw [hfunPad p] at h2
    rw [B5F.evalRich_pairCirc]
    exact h2
  rw [hgoT, hpoff]
  exact fun hcon => Bool.noConfusion hcon

/-- The product datum from the (stronger) fragment form, for the census-product
pairs (the supports are the census's own, kernel-checked). -/
theorem prodDodgeFree_of_misclassPF (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (heads : List MidRich) (restClass : List Ac0Rich)
    (hsup : ∀ g ∈ heads, g.wires.length ≤ w ∧ ∀ i ∈ g.wires, i < n)
    (hrsup : ∀ rest ∈ restClass, ∀ gg ∈ rest.gates,
      gg.wires.length ≤ w ∧ ∀ i ∈ gg.wires, i < n)
    (h : MisclassAtPF cert s w n p) : ProdDodgeFree cert s p heads restClass := by
  intro g rest hg hrest hsize hcorr
  exact h g rest hsize (by
    intro gg hgg
    rw [B5F.pairCirc, Ac0Rich.gates, List.mem_cons] at hgg
    rcases hgg with he | hgg
    · rw [he]; exact (hsup g hg).1
    · exact (hrsup rest hrest gg hgg).1)
    (by
      intro gg hgg i hi
      rw [B5F.pairCirc, Ac0Rich.gates, List.mem_cons] at hgg
      rcases hgg with he | hgg
      · rw [he] at hi; exact (hsup g hg).2 i hi
      · exact (hrsup rest hrest gg hgg).2 i hi)
    ⟨hsize, hcorr⟩

/-- **THE FRAGMENT STEP (PROVEN — the banked `certInvAC0_extend`'s
fragment-restricted mirror):** the step closes from the fragment
misclassification alone — the invariant's resistance clause is itself
fragment-quantified, so the datum's window is the invariant's window. The
conclusion is the FULL banked `B5F.CertInvAC0 (s + 1) w n (cert ++ [p])`. -/
theorem certInvAC0_extend_frag (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hp : p ∉ cert) (hplen : p.length = n)
    (hF : MisclassAtPF cert s w n p) :
    B5F.CertInvAC0 (s + 1) w n (cert ++ [p]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · rw [List.mem_singleton] at ha
      rw [ha]
      exact hplen
  · exact Step.sep_extend_last cert hcert.2.1 p
      (fun b hb => Step.offSeparated_of_ne (fun he => hp (he ▸ hb)))
  · intro c hsize hsupp hwidth
    obtain ⟨g, rest, hceq, hrestsize⟩ := B5F.rich_decomp c s hsize
    rw [hceq] at hsupp hwidth ⊢
    rcases B5F.defeats3_or_witness3 cert (B5F.pairCirc g rest) with hcor | ⟨a, ha, hne⟩
    · refine ⟨p, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), ?_⟩
      exact hF g rest hrestsize hsupp hwidth ⟨hrestsize, hcor⟩
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-- **THE INTERSECTION QUESTION AT THE WINDOW, NAMED** (the fragment-mirror of
B5L.IntersectNonempty: the pick sits in the cover's errs-set AND carries the
fragment misclassification — the datum the selection-rule form consumes). -/
def IntersectNonemptyFrag (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (p : List Bool) : Prop :=
  p.length = n ∧ p ∈ B5L.errsPoints n cover ∧ MisclassAtPF cert s w n p

/-- **THE SELECTION-RULE FORM AT THE WINDOW (PROVEN — the banked chain's
fragment-mirror: the intersection's nonemptiness → the pick → the freshness
DERIVED via B5J.errs_not_in_cert):** the constructive step closes from the
picked errs point carrying the misclassification. -/
theorem constructive_sel_from_intersection_frag (cert : List (List Bool)) (s w n : Nat)
    (cover : Ac0Rich) (p : List Bool)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hin : IntersectNonemptyFrag cert s w n cover p) :
    ∃ q : List Bool, q ∉ cert ∧ q.length = n ∧ MisclassAtPF cert s w n q :=
  ⟨p, B5J.errs_not_in_cert hcorrect
    (B5L.errs_of_errsPoints_mem n cover p hin.1 hin.2.1), hin.1, hin.2.2⟩

/-- **THE LOOP'S STEP AT THE WINDOW'S PICK (PROVEN):** the picked errs point
plugs into the fragment step — the schema's union (construction: freshness +
length; data: the fragment misclassification). -/
theorem step_from_choice_frag (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (p : List Bool)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hin : IntersectNonemptyFrag cert s w n cover p) :
    B5F.CertInvAC0 (s + 1) w n (cert ++ [p]) := by
  refine certInvAC0_extend_frag cert s w n p hcert ?_ hin.1 hin.2.2
  exact B5J.errs_not_in_cert hcorrect (B5L.errs_of_errsPoints_mem n cover p hin.1 hin.2.1)

/-- **THE WINDOWED MISCLASSIFICATION, SUPPLIED VIA B5L's MECHANISM (PROVEN):**
the emitted sample's dodge = 0 datum + the window's completeness ⟹ the
misclassification obligation AT THE WINDOW'S CLASS (every cert-correct
census-product pair errs at the pick) — misclassP_of_allErr_member's lift, at
the window's own class. -/
theorem misclassAtPW_of_allErr_member (cert : List (List Bool)) (s n : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich)
    (pairs : List (MidRich × Ac0Rich)) (p : List Bool) (hplen : p.length = n)
    (hcomplete : WinComplete cert s heads restClass pairs)
    (hmem : p ∈ B5L.allPairErrPoints cert s pairs n) :
    ∀ (g : MidRich) (rest : Ac0Rich), g ∈ heads → rest ∈ restClass → richSize rest = s →
      B5F.defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p := by
  intro g rest hg hrest hsize hF
  have hin := hcomplete g rest hg hrest hsize hF
  have hq := B5L.all_extract
    (fun pr => evalRich (pairCirc pr.1 pr.2) p != satOfBits p) pairs
    (List.mem_filter.mp hmem).2 (g, rest) hin
  exact B5J.bool_bne hq

/-! #### THE PER-WINDOW ROUTE B CLOSURE (the schema) -/

/-- **THE ROUTE B DATUM** (the emitted class's datum, packaged: the entering
point's OFF-ness, the lengths, and the fragment misclassification at the pick). -/
def RouteBDatum (cert : List (List Bool)) (s w n : Nat) (p : List Bool) : Prop :=
  satOfBits p = false ∧ (p.length = n ∧
    ((∀ a ∈ cert, a.length = n) ∧ MisclassAtPF cert s w n p))

/-- **routeB_window_step — THE S2 ROUTE B'S CLOSURE AT A WINDOW (PROVEN, the
schema):** the emitted class's datum closes the loop's step — the S2 certificate
at rung s + the entering point + the datum ⟹ the extended certificate
`cert ++ [p]` carries the S2 invariant at rung s + 1. The chain: the
intersection's nonemptiness → the pick (B5J's computed errs point, the freshness
DERIVED) → the step (the fragment-mirror of B5F.certInvAC0_extend). -/
theorem routeB_window_step (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (p : List Bool)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hperr : evalRich cover p ≠ satOfBits p)
    (hdatum : RouteBDatum cert s w n p) :
    B5F.CertInvAC0 (s + 1) w n (cert ++ [p]) :=
  certInvAC0_extend_frag cert s w n p hcert
    (B5J.errs_not_in_cert hcorrect hperr) hdatum.2.1 hdatum.2.2.2

/-- The step in `TrackInvAC0`'s own terms (the window's schema form). -/
theorem trackInvAC0_step_window (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (p : List Bool)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hperr : evalRich cover p ≠ satOfBits p)
    (hdatum : RouteBDatum cert s w n p) : TrackInvAC0 (s + 1) :=
  ⟨w, n, cert ++ [p], routeB_window_step cert s w n cover p hcert hcorrect hperr hdatum⟩

/-- The single-gate rests (the ≤1 class as Ac0Rich — the rung-1 lifts' domain). -/
def gatesAsRests (cls : List MidRich) : List Ac0Rich :=
  cls.map (fun g => Ac0Rich.mk [g])

/-! ### 5. THE PER-WINDOW RECEIPTS (the schema form: the per-window banking,
NOT the uniform ∀-s claim) -/

theorem bne_false_iff {x : Bool} : (x != false) = (x == true) := by cases x <;> rfl

/-- The dodge = 0 datum in B5L.allPairErrPoints's own predicate form. -/
theorem F6s2_all_bne : Fpairs6s2.all
    (fun pr => evalRich (pairCirc pr.1 pr.2) p6 != satOfBits p6) = true := by
  apply List.all_eq_true.mpr
  intro pr hpr
  have h := F6s2_err_true
  unfold F6s2_err at h
  have hsix := List.all_eq_true.mp h pr hpr
  rw [p6_off]
  rw [bne_false_iff]
  exact beq_iff_eq.mpr hsix

theorem hmem_allPair6s2 : p6 ∈ B5L.allPairErrPoints cert6s2 2 Fpairs6s2 6 :=
  List.mem_filter.mpr ⟨B5J.mem_inputsList 6 p6 p6_len, F6s2_all_bne⟩

-- **misclassAtP_supplied, THE WINDOW'S CLASS FORM, AT n = 6 s = 2 (the
-- emitted-window form of B5L's MisclassAtP):** the misclassification obligation
-- at the emitted window's class, via B5L.misclassP_of_allErr_member's mechanism
-- (the intersection membership + the window's completeness — the named generator
-- datum `WinComplete6s2`: the emitted (F)-class = the census's cert-correct
-- class, exact per the instrument's fire-set decomposition). The unwindowed
-- B5L.MisclassAtP (over ALL MidRich and ALL Ac0Rich, any support, any size) is
-- NOT claimed — out of window, exactly as the bank states. -/
/-- **THE PRODUCT DATUM AT n = 6 s = 2, THE EVAL LEVEL (the named theorems'
hypothesis-form siblings at the other windows):** the window's census product
is dodge-free. -/
def ProdDodgeFree6s3 : Prop :=
  ProdDodgeFree cert6s2 3 p6 censusClass6 restClass6s3

def ProdDodgeFree8s2 : Prop :=
  ProdDodgeFree cert8s2 2 p8 censusClass8 restClass8s2

def ProdDodgeFree8s3 : Prop :=
  ProdDodgeFree cert8s3 3 p8 censusClass8 restClass8s3

/-- **misclassAtP_supplied, THE WINDOW'S CLASS FORM, AT n = 6 s = 2 (the
emitted-window form of B5L's MisclassAtP, via B5L.misclassP_of_allErr_member's
mechanism: the intersection membership + the window's completeness):** the
misclassification obligation at the emitted window's class. The unwindowed
B5L.MisclassAtP (over ALL MidRich and ALL Ac0Rich, any support, any size) is
NOT claimed — out of window, exactly as the bank states. The window's
completeness `WinComplete6s2` is the named generator datum (hypothesis-form):
the emitted (F)-class = the census's cert-correct class, exact per the
instrument's fire-set decomposition. -/
theorem misclassAtP_supplied_win6s2 (hcomplete6s2 : WinComplete6s2) :
    ∀ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass6 → rest ∈ restClass6s2 →
      richSize rest = 2 → B5F.defPairF3 cert6s2 2 g rest →
      evalRich (pairCirc g rest) p6 ≠ satOfBits p6 :=
  misclassAtPW_of_allErr_member cert6s2 2 6 censusClass6 restClass6s2 Fpairs6s2 p6 p6_len
    hcomplete6s2 hmem_allPair6s2

/-- **THE SUPPLY AT n = 6 s = 2 (PROVEN, conditional only on the window lift):**
the fragment misclassification at the entering point, at the datum's own rung —
the corrected intersection's bank consumed (the kernel-checked census-product
scan `prodDodgeFree6s2_eval`). -/
def ProdDodgeFree6s2 : Prop :=
  ProdDodgeFree cert6s2 2 p6 censusClass6 restClass6s2



theorem c0gate6_supp : c0gate6.wires.length ≤ 2 := by
  simp [c0gate6, G0c]

theorem c0gate6_wid : ∀ i ∈ c0gate6.wires, i < 6 := by
  simp [c0gate6, G0c]

theorem c0gate8_supp : c0gate8.wires.length ≤ 2 := by
  simp [c0gate8, G0c]

theorem c0gate8_wid : ∀ i ∈ c0gate8.wires, i < 8 := by
  simp [c0gate8, G0c]


theorem misclassAtPF_supplied_win6s2
    (hprod2 : ProdDodgeFree6s2)
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 2 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 2 2 6 p6 censusClass6 restClass6s2
    c0gate6 c0gate6_false c0gate6_supp c0gate6_wid cert6s2_len p6_len p6_off
    hprod2 hlift2) 2 (Nat.le_refl 2)

/-- The rung-1 half of the datum: the ≤2-rest class covers the rung-1 (F)-pairs
via the absorbed-gate padding (r = 1 ≤ s = 2). -/
theorem hF1_of_datum6s2
    (hprod2 : ProdDodgeFree6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 1 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 2 2 6 p6 censusClass6 restClass6s2
    c0gate6 c0gate6_false c0gate6_supp c0gate6_wid cert6s2_len p6_len p6_off
    hprod2 hlift2) 1 (by omega)

/-- **routeB_win6_s2 — THE ROUTE B RECEIPT AT n = 6 s = 2 (the schema):** the
step from rung 1 to rung 2 at the window: the entering cert's rung-1 invariant
(hypothesis; its function-level resistance kernel-checked above) + the datum
(the ≤2-rest (F)-class, kernel-checked end to end except the window lift)
⟹ the extended certificate `cert6s2 ++ [p6]` (= the run's A) carries the S2
invariant at rung 2. -/
theorem routeB_win6_s2 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hprod2 : ProdDodgeFree6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    B5F.CertInvAC0 2 2 6 (cert6s2 ++ [p6]) :=
  routeB_window_step cert6s2 1 2 6 cover6s2 p6 hcert1 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover6s2_ok.left a ha)) cover6s2_ok.2
    ⟨p6_off, p6_len, cert6s2_len, hF1_of_datum6s2 hprod2 hlift1 hlift2⟩

theorem trackInvAC0_win6_s2 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hprod2 : ProdDodgeFree6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) : TrackInvAC0 2 :=
  ⟨2, 6, cert6s2 ++ [p6], routeB_win6_s2 hcert1 hprod2 hlift1 hlift2⟩


-- prodDodgeFree6s2_eval is supplied by B5QS2PortE (the port).

theorem misclassAtPF_win6s2
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 2 2 6 p6 :=
  misclassAtPF_supplied_win6s2 prodDodgeFree6s2_eval hlift2

theorem routeB_win6_s2_full (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    B5F.CertInvAC0 2 2 6 (cert6s2 ++ [p6]) :=
  routeB_win6_s2 hcert1 prodDodgeFree6s2_eval hlift1 hlift2

theorem trackInvAC0_win6_s2_full (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) : TrackInvAC0 2 :=
  ⟨2, 6, cert6s2 ++ [p6], routeB_win6_s2_full hcert1 hlift1 hlift2⟩
/-- **THE SUPPLY AT n = 6 s = 3 (conditional on the window lift + the window's
product datum — the instrument's exact fire-set-decomposition enumeration, the
named load `ProdDodgeFree6s3`):** the fragment misclassification at the datum's
own rung. -/
theorem misclassAtPF_supplied_win6s3
    (hprod3 : ProdDodgeFree6s3)
    (hlift3 : WindowLift cert6s2 3 2 6 censusClass6 restClass6s3) :
    MisclassAtPF cert6s2 3 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 3 2 6 p6 censusClass6 restClass6s3
    c0gate6 c0gate6_false c0gate6_supp c0gate6_wid cert6s2_len p6_len p6_off
    hprod3 hlift3) 3 (Nat.le_refl 3)

/-- **routeB_win6_s3 — THE ROUTE B RECEIPT AT n = 6 s = 3 (the schema):** the
same step at the s = 3 rung's datum (46792 emitted pairs, all erring at p).
The entering cert's resistance rung is 1, so the receipt closes rung 2 — the
rung-3 resistance of the run's A is the rung-3 verdict's own content, named in
the ledger. -/
theorem routeB_win6_s3 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hprod3 : ProdDodgeFree6s3)
    (hlift3 : WindowLift cert6s2 3 2 6 censusClass6 restClass6s3) :
    B5F.CertInvAC0 2 2 6 (cert6s2 ++ [p6]) :=
  routeB_window_step cert6s2 1 2 6 cover6s2 p6 hcert1 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover6s2_ok.left a ha)) cover6s2_ok.2
    ⟨p6_off, p6_len, cert6s2_len,
      (misclassPF_of_padded_datum cert6s2 3 2 6 p6 censusClass6 restClass6s3
        c0gate6 c0gate6_false c0gate6_supp c0gate6_wid cert6s2_len p6_len p6_off
        hprod3 hlift3) 1 (by omega)⟩

theorem trackInvAC0_win6_s3 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hprod3 : ProdDodgeFree6s3)
    (hlift3 : WindowLift cert6s2 3 2 6 censusClass6 restClass6s3) : TrackInvAC0 2 :=
  ⟨2, 6, cert6s2 ++ [p6], routeB_win6_s3 hcert1 hlift1 hprod3 hlift3⟩

/-- **THE VACUOUS SUPPLY AT n = 8 s = 2 (the banked vacuity consumed):** the
census product's cert-correct class is EMPTY at this rung (SINGLE heads,
PADDED × SINGLE N = 0 — the instrument's exact enumeration, the named load
`ProdDodgeFree8s2`: the product datum holds vacuously over the empty (F)-class),
so the fragment misclassification holds — via the general datum-consumption
lemma (the twin route: a cert-correct fragment pair would twin into the empty
class). -/
theorem misclassAtPF_vacuous_win8s2
    (hprod2 : ProdDodgeFree8s2)
    (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) :
    MisclassAtPF cert8s2 2 2 8 p8 :=
  (misclassPF_of_padded_datum cert8s2 2 2 8 p8 censusClass8 restClass8s2
    c0gate8 c0gate8_false c0gate8_supp c0gate8_wid cert8s2_len p8_len p8_off
    hprod2 hlift2) 2 (Nat.le_refl 2)

/-- **routeB_win8_s2 — THE ROUTE B RECEIPT AT n = 8 s = 2 (the schema):** the
step from rung 2 to rung 3 at the window, riding the VACUITY (the vacuous
supply) — the entering cert's rung-2 invariant's function-level resistance is
the banked datum (the generator's exact enumeration: 0 correct ≤2 class
circuits on cert8s2), carried as the hypothesis's evidence. -/
theorem routeB_win8_s2 (hcert2 : B5F.CertInvAC0 2 2 8 cert8s2)
    (hprod2 : ProdDodgeFree8s2)
    (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) :
    B5F.CertInvAC0 3 2 8 (cert8s2 ++ [p8]) :=
  routeB_window_step cert8s2 2 2 8 cover8s2 p8 hcert2 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover8s2_ok.1 a ha)) cover8s2_ok.2
    ⟨p8_off, p8_len, cert8s2_len, misclassAtPF_vacuous_win8s2 hprod2 hlift2⟩

theorem trackInvAC0_win8_s2 (hcert2 : B5F.CertInvAC0 2 2 8 cert8s2)
    (hprod2 : ProdDodgeFree8s2)
    (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) : TrackInvAC0 3 :=
  ⟨2, 8, cert8s2 ++ [p8], routeB_win8_s2 hcert2 hprod2 hlift2⟩

/-- **THE SUPPLY AT n = 8 s = 3 (conditional on the window lift + the window's
product datum `ProdDodgeFree8s3`):** the fragment misclassification at the
datum's own rung (40 emitted pairs, all erring at p, dodge = 0). -/
theorem misclassAtPF_supplied_win8s3
    (hprod3 : ProdDodgeFree8s3)
    (hlift3 : WindowLift cert8s3 3 2 8 censusClass8 restClass8s3) :
    MisclassAtPF cert8s3 3 2 8 p8 :=
  (misclassPF_of_padded_datum cert8s3 3 2 8 p8 censusClass8 restClass8s3
    c0gate8 c0gate8_false c0gate8_supp c0gate8_wid cert8s3_len p8_len p8_off
    hprod3 hlift3) 3 (Nat.le_refl 3)

/-- **routeB_win8_s3 — THE ROUTE B RECEIPT AT n = 8 s = 3 (the schema):** the
step from rung 3 to rung 4 at the window (the entering cert's resistance rung
is 3 — the generator's exact enumeration: 0 correct ≤3 class circuits on
cert8s3) ⟹ the extended certificate `cert8s3 ++ [p8]` (= the run's A) carries
the S2 invariant at rung 4 — one rung BEYOND the s ≤ 3 sweep window, a
consequence of the banked data. -/
theorem routeB_win8_s3 (hcert3 : B5F.CertInvAC0 3 2 8 cert8s3)
    (hprod3 : ProdDodgeFree8s3)
    (hlift3 : WindowLift cert8s3 3 2 8 censusClass8 restClass8s3) :
    B5F.CertInvAC0 4 2 8 (cert8s3 ++ [p8]) :=
  routeB_window_step cert8s3 3 2 8 cover8s3 p8 hcert3 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover8s3_ok.1 a ha)) cover8s3_ok.2
    ⟨p8_off, p8_len, cert8s3_len, misclassAtPF_supplied_win8s3 hprod3 hlift3⟩

theorem trackInvAC0_win8_s3 (hcert3 : B5F.CertInvAC0 3 2 8 cert8s3)
    (hprod3 : ProdDodgeFree8s3)
    (hlift3 : WindowLift cert8s3 3 2 8 censusClass8 restClass8s3) : TrackInvAC0 4 :=
  ⟨2, 8, cert8s3 ++ [p8], routeB_win8_s3 hcert3 hprod3 hlift3⟩

/-- The rung-2→3 step at the s = 3 run's certificate (the datum covers r = 2
as well; the s = 2 rung's invariant there rides the same resistance datum). -/
theorem routeB_win8_s3_r2 (hcert2 : B5F.CertInvAC0 2 2 8 cert8s3)
    (hprod3 : ProdDodgeFree8s3)
    (hlift3 : WindowLift cert8s3 3 2 8 censusClass8 restClass8s3) :
    B5F.CertInvAC0 3 2 8 (cert8s3 ++ [p8]) :=
  routeB_window_step cert8s3 2 2 8 cover8s3 p8 hcert2 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover8s3_ok.1 a ha)) cover8s3_ok.2
    ⟨p8_off, p8_len, cert8s3_len,
      (misclassPF_of_padded_datum cert8s3 3 2 8 p8 censusClass8 restClass8s3
        c0gate8 c0gate8_false c0gate8_supp c0gate8_wid cert8s3_len p8_len p8_off
        hprod3 hlift3) 2 (by omega)⟩

/-! ### 6. THE HONESTY LEDGER (what closed, what the windows say) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- the finite-class form: `censusClass6` (164) / `censusClass8` (298) as
  explicit Lean Lists of MidRich, with `census_class_correct_6` /
  `census_class_correct_8` — the banked counts, the well-formed fragment
  support, the pairwise functional distinctness over the 2^n inputs, and the
  functional completeness over the fragment's syntactic domain (the gate half
  of the window lift, kernel-checked: `census*_fun_complete`);
- the window frames: the entering certificates, labels, entering points (OFF),
  the FINAL-STEP covers (correct on cert, errs at p) and THE COMPUTED PICK
  (`B5J.firstErr` = p at every rung — the witness is the loop's errs[0],
  exhibited, not filtered-for);
- the corrected class's datum, kernel-checked per window: the emitted
  (F)-classes (2716 / 46792 / 40 pairs; 0 = vacuous at n = 8 s = 2) with every
  emitted pair cert-correct AND erring at the entering point (dodge = 0,
  err-frac exactly 1.000), the per-window validity checks, and at n = 6 s = 2
  THE CENSUS-PRODUCT SCAN AT THE GROUP LEVEL (the instrument's fire-set
  decomposition's Lean form): the signature groups + their coverage + the
  group-pair scan (`grpScan6s2`) lifted to the whole census product
  (`prodDodgeFree6s2_sig`) and to the eval level (`prodDodgeFree6s2_eval`);
- the misclassification supply: `misclassAtP_supplied_win6s2` (the window's
  class form via B5L.misclassP_of_allErr_member's mechanism, conditional on the
  named generator datum `WinComplete6s2`),
  `misclassAtPF_supplied_win6s2` / `_win6s3` / `_win8s3` and the vacuous
  `_win8s2` (the general datum-consumption lemma
  `misclassPF_of_padded_datum`: the absorbed-gate padding carries every
  r ≤ s rung's (F)-pairs to the datum's rung function-identically);
- the Route B closures: `certInvAC0_extend_frag` (the banked step's
  fragment-restricted mirror, concluding the FULL banked B5F.CertInvAC0),
  the chain's fragment-mirror (`IntersectNonemptyFrag`,
  `constructive_sel_from_intersection_frag`, `step_from_choice_frag`), and
  `routeB_window_step` (the datum → CertInvAC0 (s+1) w n (cert ++ [p])) with
  the receipts `routeB_win6_s2`, `routeB_win6_s3`, `routeB_win8_s2`,
  `routeB_win8_s3` (+ the rung-2→3 variant) and their `TrackInvAC0` forms;
- the s = 1 boundary: `dodge6s1_neg` / `dodge8s1_neg` (the banked dodging
  pairs, kernel-checked cert-correct AND silent at the entering point — the
  misclassification obligation is NOT SUPPLIED there, even in the fragment:
  `dodge*_neg_frag`).

**THE NAMED LOADS (hypothesis-form, precisely — never glossed as supplied):**
- the window lifts `WindowLift` (the gate half is kernel-checked over the
  finite syntactic domain; the rest half is the banked padding closure — the
  instrument's exact OR-function-level dedup; the transfer to the unbounded
  fragment quantifier is not kernel-checked);
- the rung-r invariants `hcert` at the entering certs (the receipts'
  antecedents; their function-level resistance data: kernel-checked at n = 6
  via the emitted classes, the generator's exact enumeration at n = 8 — 0
  correct ≤2 / ≤3 class circuits on the entering certs, reproduced);
- the window completeness `WinComplete6s2` and the product data
  `ProdDodgeFree6s3` / `ProdDodgeFree8s2` / `ProdDodgeFree8s3` at the other
  windows (the emitted classes' membership-completeness and the census
  products' dodge-freeness beyond the n = 6 s = 2 group scan are the
  instrument's exact enumerations — the bank's own cross-checks carried as
  provenance, never claimed as theorems).

**THE WINDOW LIMITS:** the receipts close the rung each entering cert's
resistance supports: rung 2 at n = 6 (the entering cert resists ≤1; the 22
correct ≤2 class circuits on it are the loop's own covers' fragments), rung 3
and 4 at n = 8 (the entering cert resists ≤3). Out of window: B5F.CertInvAC0's
resistance clause and B5L.MisclassAtP quantify over ALL MidRich and ALL
Ac0Rich (any support, any size), larger n, asymptotics — the
fragment-restricted forms here are the window's own class, exactly as
intersection_correct.json states. NO uniform ∀-s claim is made anywhere.

**The circle is unchanged. Toy-and-filter work only; every schema, measure,
predicate and datum above is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. A rung that fails is a banked negative. There is
NO P = NP claim and NO P ≠ NP claim of any kind here or downstream. NO P vs NP
claim anywhere.**
-/

end B5Q




