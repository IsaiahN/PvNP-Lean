import LeanReceipts.ToyEF

/-!
# PremiseEFCert — the EF continuation's certificate layer: the checkable proof
# certificates and the extraction theorem

THE MINT (the B1–A overlap's concrete toy-EF instantiation, per the named overlap in
ConditionalComplementSeal.lean's `PrvCheckable` docstring: "the extraction direction —
ANY accepting witness for s yields SOME proof of s. (b) is the load-bearing clause: a
concrete EF instantiation supplies it with its validity check").

THE CERTIFICATE TREE (`EFCert`): the toy-EF proof object's rule skeleton, WITHOUT the
membership-proof fields — a finite bit-checkable certificate. Each rule node is
head-determined: the rule's principal formula is the CURRENT sequent's head (the ant-
or suc-head per the landed ToyEFProof constructor shapes), so a certificate tree plus
the end-sequent fully determines the derivation attempt.

THE CHECKER (`certCheck`): the structural validity check — a fuel-threaded computable
function (the toy's own parseLenF fuel pattern): each node verifies its rule's local
validity against the current sequent (the membership tests by `decide`, the head
destructures) and recurses into the premises with the recomputed sequents. The fuel
is the certificate-depth budget.

THE EXTRACTION THEOREM (`certCheck_sound`): a certificate that PASSES the check
yields a genuine proof object — `Nonempty (ToyEFProof Γ Δ)` (the Nonempty form: the
proof objects are Type-valued inductive datatypes, so the Prop-level existence is
Nonempty; the stronger constructive form is the object itself, obtainable from the
check's accepting witness — the extraction direction PrvCheckable's clause names).
This is piece (b) of the mint: the check's accepting witness = the proof object.

DECIDE-COST MAP: no kernel decides on finite data; the checker's membership tests are
`decide (f ∈ Γ)`-shaped (decidable, small lists at the toy scale); the extraction
theorem is a 13-case structural induction mirroring toyef_sound's bookkeeping. No
chunking required. Est. compile: minutes.

NO P VS NP CLAIM. The canary stays a hypothesis; the mint fills the EXTRACTION
clause, never the canary.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE CERTIFICATE TREE: the toy-EF proof object's rule skeleton. `cax f` carries
the shared formula (the checker decides both memberships); `ccut f` carries the cut
formula; every other node is head-determined (the principal formula is the current
sequent's ant- or suc-head, per the landed ToyEFProof constructor shapes). -/
inductive EFCert : Type where
  | cax (f : EForm)
  | clfls
  | clneg (c : EFCert)
  | crneg (c : EFCert)
  | clconj (c : EFCert)
  | crconj (c1 c2 : EFCert)
  | cldisj (c1 c2 : EFCert)
  | crdisj (c : EFCert)
  | cwkl (c : EFCert)
  | cwkr (c : EFCert)
  | ccut (f : EForm) (c1 c2 : EFCert)
  | cdefAxL
  | cdefAxR

/-- THE STRUCTURAL CHECKER: a certificate is valid for the end-sequent (Γ, Δ) when
every node's rule is locally valid against the current sequent and all premises
check. The fuel is the certificate-depth budget (the toy's own parseLenF pattern). -/
def certCheck : Nat → List EForm → List EForm → EFCert → Bool
  | 0, _, _, _ => false
  | fuel + 1, Γ, Δ, .cax f => decide (f ∈ Γ) && decide (f ∈ Δ)
  | fuel + 1, Γ, Δ, .clfls =>
      match Γ with
      | EForm.eF :: _ => true
      | _ => false
  | fuel + 1, Γ, Δ, .clneg c =>
      match Γ with
      | EForm.eN f :: Γ' => certCheck fuel Γ' (f :: Δ) c
      | _ => false
  | fuel + 1, Γ, Δ, .crneg c =>
      match Δ with
      | EForm.eN f :: Δ' => certCheck fuel (f :: Γ) Δ' c
      | _ => false
  | fuel + 1, Γ, Δ, .clconj c =>
      match Γ with
      | EForm.eC f g :: Γ' => certCheck fuel (f :: g :: Γ') Δ c
      | _ => false
  | fuel + 1, Γ, Δ, .crconj c1 c2 =>
      match Δ with
      | EForm.eC f g :: Δ' =>
          certCheck fuel Γ (f :: Δ') c1 && certCheck fuel Γ (g :: Δ') c2
      | _ => false
  | fuel + 1, Γ, Δ, .cldisj c1 c2 =>
      match Γ with
      | EForm.eO f g :: Γ' =>
          certCheck fuel (f :: Γ') Δ c1 && certCheck fuel (g :: Γ') Δ c2
      | _ => false
  | fuel + 1, Γ, Δ, .crdisj c =>
      match Δ with
      | EForm.eO f g :: Δ' => certCheck fuel Γ (f :: g :: Δ') c
      | _ => false
  | fuel + 1, Γ, Δ, .cwkl c =>
      match Γ with
      | _ :: Γ' => certCheck fuel Γ' Δ c
      | _ => false
  | fuel + 1, Γ, Δ, .cwkr c =>
      match Δ with
      | _ :: Δ' => certCheck fuel Γ Δ' c
      | _ => false
  | fuel + 1, Γ, Δ, .ccut f c1 c2 =>
      certCheck fuel Γ (f :: Δ) c1 && certCheck fuel (f :: Γ) Δ c2
  | fuel + 1, Γ, Δ, .cdefAxL =>
      match Γ with
      | EForm.eR f :: _ =>
          match Δ with
          | h :: _ => if h = f then true else false
          | _ => false
      | _ => false
  | fuel + 1, Γ, Δ, .cdefAxR =>
      match Δ with
      | EForm.eR f :: _ =>
          match Γ with
          | h :: _ => if h = f then true else false
          | _ => false
      | _ => false

/-- THE EXTRACTION THEOREM (piece (b) of the mint): a certificate that passes the
check yields a genuine toy-EF proof object of the end-sequent. The proof objects are
Type-valued inductive datatypes, so the Prop-level existence is `Nonempty` — the
stronger constructive form is the object itself, recoverable from the check's
accepting witness (the extraction direction PrvCheckable's clause names). -/
theorem certCheck_sound : ∀ (fuel : Nat) (Γ Δ : List EForm) (c : EFCert),
    certCheck fuel Γ Δ c = true → Nonempty (ToyEFProof Γ Δ) := by
  intro fuel
  induction fuel with
  | zero => intro Γ Δ c h; simp [certCheck] at h
  | succ fuel ih =>
    intro Γ Δ c h
    cases c with
    | cax f =>
        unfold certCheck at h
        simp only [decide_eq_true_iff, Bool.and_eq_true_iff] at h
        exact ⟨ToyEFProof.ax Γ Δ f h.1 h.2⟩
    | clfls =>
        unfold certCheck at h
        cases Γ with
        | nil => simp at h
        | cons g Γ' =>
          cases g with
          | eF => exact ⟨ToyEFProof.lfls Γ' Δ⟩
          | _ => simp at h
    | clneg c =>
        unfold certCheck at h
        cases Γ with
        | nil => simp at h
        | cons g Γ' =>
          cases g with
          | eN f =>
            obtain ⟨p⟩ := ih Γ' (f :: Δ) c h
            exact ⟨ToyEFProof.lneg Γ' Δ f p⟩
          | _ => simp at h
    | crneg c =>
        unfold certCheck at h
        cases Δ with
        | nil => simp at h
        | cons g Δ' =>
          cases g with
          | eN f =>
            obtain ⟨p⟩ := ih (f :: Γ) Δ' c h
            exact ⟨ToyEFProof.rneg Γ Δ' f p⟩
          | _ => simp at h
    | clconj c =>
        unfold certCheck at h
        cases Γ with
        | nil => simp at h
        | cons g Γ' =>
          cases g with
          | eC f g2 =>
            obtain ⟨p⟩ := ih (f :: g2 :: Γ') Δ c h
            exact ⟨ToyEFProof.lconj Γ' Δ f g2 p⟩
          | _ => simp at h
    | crconj c1 c2 =>
        unfold certCheck at h
        cases Δ with
        | nil => simp at h
        | cons g Δ' =>
          cases g with
          | eC f g2 =>
            obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨p1⟩ := ih Γ (f :: Δ') c1 ha
            obtain ⟨p2⟩ := ih Γ (g2 :: Δ') c2 hb
            exact ⟨ToyEFProof.rconj Γ Δ' f g2 p1 p2⟩
          | _ => simp at h
    | cldisj c1 c2 =>
        unfold certCheck at h
        cases Γ with
        | nil => simp at h
        | cons g Γ' =>
          cases g with
          | eO f g2 =>
            obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨p1⟩ := ih (f :: Γ') Δ c1 ha
            obtain ⟨p2⟩ := ih (g2 :: Γ') Δ c2 hb
            exact ⟨ToyEFProof.ldisj Γ' Δ f g2 p1 p2⟩
          | _ => simp at h
    | crdisj c =>
        unfold certCheck at h
        cases Δ with
        | nil => simp at h
        | cons g Δ' =>
          cases g with
          | eO f g2 =>
            obtain ⟨p⟩ := ih Γ (f :: g2 :: Δ') c h
            exact ⟨ToyEFProof.rdisj Γ Δ' f g2 p⟩
          | _ => simp at h
    | cwkl c =>
        unfold certCheck at h
        cases Γ with
        | nil => simp at h
        | cons g Γ' =>
          obtain ⟨p⟩ := ih Γ' Δ c h
          exact ⟨ToyEFProof.wkl Γ' Δ g p⟩
    | cwkr c =>
        unfold certCheck at h
        cases Δ with
        | nil => simp at h
        | cons g Δ' =>
          obtain ⟨p⟩ := ih Γ Δ' c h
          exact ⟨ToyEFProof.wkr Γ Δ' g p⟩
    | ccut f c1 c2 =>
        unfold certCheck at h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨p1⟩ := ih Γ (f :: Δ) c1 ha
        obtain ⟨p2⟩ := ih (f :: Γ) Δ c2 hb
        exact ⟨ToyEFProof.cut Γ Δ f p1 p2⟩
    | cdefAxL =>
        unfold certCheck at h
        cases Γ with
        | nil => simp at h
        | cons g Γ' =>
          cases g with
          | eR f =>
            cases Δ with
            | nil => simp at h
            | cons hb Δ'' =>
              by_cases hEq : hb = f
              · rw [hEq]
                exact ⟨ToyEFProof.defAxL Γ' Δ'' f⟩
              · simp [hEq] at h
          | _ => simp at h
    | cdefAxR =>
        unfold certCheck at h
        cases Δ with
        | nil => simp at h
        | cons g Δ' =>
          cases g with
          | eR f =>
            cases Γ with
            | nil => simp at h
            | cons hb Γ'' =>
              by_cases hEq : hb = f
              · rw [hEq]
                exact ⟨ToyEFProof.defAxR Γ'' Δ' f⟩
              · simp [hEq] at h
          | _ => simp at h
