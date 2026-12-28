# TIERC_44 — records-only cslib-frontier API inventory for GapP/PP/SharpP and Valiant–Vazirani isolation

MODE: grounded. Room: TIERC_44 (parallel room 3/3). Deliverable: this file ONLY. No `.lean` file touched; no build run; no push. No P=NP or P≠NP claim.

## Closure declaration and fixed tolerance

- **[D] `closure(Γ)` declared before the census:** `closure(Γ)` = `cslib-frontier` at pinned rev `4e3058677529fddd9cbef66184387b976c00e4b0` (verified by `git rev-parse HEAD` inside `PvNP-Lean/lean/.lake/packages/cslib-frontier`; working tree clean) + in-repo TierC up to and including `lean/FrontierTierC41.lean`. **Census scope:** all `.lean` files under `CslibFrontier/` in that pinned checkout, read for exact declarations and quoted statements; in-repo TierC files read only to fix the closure boundary, not to import claims. This is a **finite, pinned closure**, so every "ABSENT" below means *absent from `closure(Γ)`*, not mathematically nonexistent. Unclosed-universe / compound-of-∞ caveat: cslib-frontier is an evolving library (infinite future extension), so a missing bridge in `closure(Γ)` is a formal condition on this room's closure, not a proof of unprovability, and no absence is promoted to a receipt. No new atom or receipt is introduced by this room.
- **[A] Sliderule / how tolerance fixed in advance, refusal booked, never re-widened:** the acceptance bar is an exact declaration name plus a verbatim-quoted statement in a named pinned module. Anything not literally present in `closure(Γ)` is booked as ABSENT/MISSING with its search pattern; no re-widening to `papers/`, `formal-math/`, `cslib-frontier-latest/`, blog/citation claims, or "morally equivalent" theorems, and no post-hoc broadening of what counts as a bridge. Absence is a refusal to assert, not a theorem.
- **[B] Fractional coverage:** sampling files by keyword across the tree is legitimate **search**, not a proof obligation. Coverage percentages or Monty-Hall-style partial fractional hits are not reported as receipts; only exact quoted declarations discharge an obligation.
- **[C] Unbundle-vs-import:** where a compound residue is actually two named errors, the two moves are kept independent. Here the compound "Lemma 17.7 residue" splits into at least two distinct named items: (i) the `PP = P ⇔ #P = FP` equivalence (a class-equivalence bridge) and (ii) Valiant–Vazirani affine-hash isolation vs Mulmuley–Vazirani–Vazirani weighted isolation (two different named isolation lemmas). Importing an isolation lemma does not discharge the class-equivalence bridge, and unbundling the equivalence does not supply an isolation lemma. They are booked separately in §7.

All statements below are quoted verbatim (up to line wrapping) from the pinned source files. Module path `M` means the Lean import `CslibFrontier.M` at file `CslibFrontier/M.lean`. All names live under `namespace Cslib.Complexity` unless noted.

---

## 1. `GapP` definitions and closure under addition/subtraction

### 1.1 Core definitions — `Computability.Complexity.Classes.SharpP` (`SharpP.lean`)

```lean
def SharpP (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
      ∀ a, f a = acceptCount V a (p.eval (enc a).length)}

def GapP (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ SharpP enc, ∃ f₂ ∈ SharpP enc, ∀ a, g a = f₁ a - f₂ a}

theorem mem_SharpP {f : α → ℕ} : f ∈ SharpP enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
      ∀ a, f a = acceptCount V a (p.eval (enc a).length) :=
  Iff.rfl

theorem mem_GapP {g : α → ℤ} :
    g ∈ GapP enc ↔ ∃ f₁ ∈ SharpP enc, ∃ f₂ ∈ SharpP enc, ∀ a, g a = f₁ a - f₂ a :=
  Iff.rfl
```

`GapP` is defined as differences of `#P` functions (Fenner–Fortnow–Kurtz characterization taken as definition), not directly as accepting-minus-rejecting paths; the native machine characterization is available below.

### 1.2 Ring closure — `Computability.Complexity.Classes.SharpP.Closure` (`SharpP/Closure.lean`)

```lean
theorem GapP.neg_mem {g : α → ℤ} (hg : g ∈ GapP enc) : -g ∈ GapP enc   -- in SharpP.lean

theorem GapP.add_mem {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapP enc) (h₂ : g₂ ∈ GapP enc) :
    g₁ + g₂ ∈ GapP enc

theorem GapP.mul_mem {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapP enc) (h₂ : g₂ ∈ GapP enc) :
    g₁ * g₂ ∈ GapP enc

def GapP.subring (enc : α ↪ List Bool) : Subring (α → ℤ) where
  carrier := GapP enc
  mul_mem' := mul_mem
  one_mem' := one_mem
  add_mem' := add_mem
  zero_mem' := zero_mem
  neg_mem' := neg_mem

theorem GapP.sub_mem' {g₁ g₂ : α → ℤ} (h₁ : g₁ ∈ GapP enc) (h₂ : g₂ ∈ GapP enc) :
    g₁ - g₂ ∈ GapP enc :=
  (subring enc).sub_mem h₁ h₂

theorem GapP.zero_mem : (0 : α → ℤ) ∈ GapP enc
theorem GapP.one_mem : (1 : α → ℤ) ∈ GapP enc
theorem GapP.natCast_mem (n : ℕ) : (n : α → ℤ) ∈ GapP enc
theorem GapP.pow_mem {g : α → ℤ} (h : g ∈ GapP enc) (n : ℕ) : g ^ n ∈ GapP enc
theorem GapP.sum_mem {ι : Type*} (s : Finset ι) {g : ι → α → ℤ} (h : ∀ i ∈ s, g i ∈ GapP enc) :
    ∑ i ∈ s, g i ∈ GapP enc
theorem GapP.prod_mem {ι : Type*} (s : Finset ι) {g : ι → α → ℤ} (h : ∀ i ∈ s, g i ∈ GapP enc) :
    ∏ i ∈ s, g i ∈ GapP enc
theorem GapP.comp_mem {β : Type} {encB : β ↪ List Bool} {f : β → ℤ} {g : α → β}
    (hf : f ∈ GapP encB) (hg : ComputableInPolyTime g enc encB) :
    f ∘ g ∈ GapP enc
```

Companion `#P` closure (used to build `M₀ + M₁`): `SharpP.add_mem`, `SharpP.mul_mem`, `SharpP.subsemiring`, `SharpP.one_mem`, `SharpP.two_pow_mem`, `SharpP.exists_two_pow_sub_mem`, `SharpP.natCast_mem_GapP`, `SharpP.comp_mem`, `mem_SharpP_of_polyTime_length`.

### 1.3 Polynomial-time and conditional closure — `Computability.Complexity.Classes.SharpP.PolyTime` (`SharpP/PolyTime.lean`)

```lean
theorem mem_SharpP_of_polyTime {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    f ∈ SharpP enc

theorem mem_GapP_of_polyTime {f : α → ℤ} (hf : ComputableInPolyTime f enc encIntBin) :
    f ∈ GapP enc

theorem GapP.ite_mem {c : α → Bool} {f g : α → ℤ}
    (hc : ComputableInPolyTime c enc encBool)
    (hf : f ∈ GapP enc) (hg : g ∈ GapP enc) :
    (fun a => if c a then f a else g a) ∈ GapP enc
```

### 1.4 Native machine characterization (for `M₀ + M₁` as a single machine)

- `Computability.Complexity.Classes.SharpP.Characterization` (`SharpP/Characterization.lean`):
```lean
theorem mem_SharpP_iff_exists_machine :
    f ∈ SharpP enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
        (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
          machine.HaltsWithin (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) ∧
          machine.acceptCount (clock.eval (enc a).length)
            (Cfg.init machine.initial (enc a)) = f a
```
- `Computability.Complexity.Classes.SharpP.GapMachine` (`SharpP/GapMachine.lean`):
```lean
theorem mem_GapP_iff_exists_machine :
    g ∈ GapP enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
        (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
          machine.HaltsWithin (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) ∧
          (machine.acceptCount (clock.eval (enc a).length)
              (Cfg.init machine.initial (enc a)) : ℤ) -
            machine.rejectCount (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) =
            g a
```
Also `Turing.MultiTapeCTM.exists_verifier_difference_machine` in the same module builds a single native selector machine whose signed gap equals `#accept positive - #accept negative`. For the `M₀ + M₁` construction, `GapP.add_mem` + `mem_GapP_iff_exists_machine` suffice algebraically; the constructive single-machine parallel composition is supplied by `exists_verifier_difference_machine` for differences of `#P` counts.

### 1.5 Relativized GapP — `Computability.Complexity.Classes.SharpP.Oracle` and `.Oracle.Closure`

```lean
def SharpPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      ∀ a, f a = acceptCount V a (p.eval (enc a).length)}

def GapPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ SharpPWithOracle A enc, ∃ f₂ ∈ SharpPWithOracle A enc,
    ∀ a, g a = (f₁ a : ℤ) - f₂ a}

theorem SharpPWithOracle_eq_SharpP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    SharpPWithOracle A enc = SharpP enc
theorem GapPWithOracle_eq_GapP (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    GapPWithOracle A enc = GapP enc
```
`SharpP/Oracle/Closure.lean` adds `mem_SharpPWithOracle_of_polyTime`, `mem_GapPWithOracle_of_polyTime`, `SharpPWithOracle.comp_mem`, `GapPWithOracle.comp_mem`, `SharpPWithOracle.exists_le_two_pow`, `SharpPWithOracle.sum_bits_mem`, `GapPWithOracle.sum_bits_mem`. `SharpP/Oracle/Products.lean` adds `GapPWithOracle.prod_range_mem` and `SharpPWithOracle.prod_range_mem`; `WPP/Robustness.lean` adds `GapP.prod_sub_mem`.

---

## 2. `PP` definition, majority/certificate-count characterization, and absence of `PP = P ⇔ #P = FP`

### 2.1 Core definition — `Computability.Complexity.Classes.PP` (`PP.lean`)

```lean
def DecidesByMajority (enc : α ↪ List Bool) (p : Polynomial ℕ) (V : α × List Bool → Bool)
    (A : Set α) : Prop :=
  ∀ a, a ∈ A ↔ 2 ^ p.eval (enc a).length < 2 * acceptCount V a (p.eval (enc a).length)

def PP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ DecidesByMajority enc p V A}

theorem mem_PP {A : Set α} : A ∈ PP enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ DecidesByMajority enc p V A :=
  Iff.rfl

theorem BPP_subset_PP : BPP enc ⊆ PP enc
```

### 2.2 Characterizations — `Computability.Complexity.Classes.PP.Characterization` (`PP/Characterization.lean`)

```lean
def DecidesByNonstrictMajority (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, a ∈ A ↔ 2 ^ p.eval (enc a).length ≤ 2 * acceptCount V a (p.eval (enc a).length)

theorem mem_PP_iff_decidesByNonstrictMajority {A : Set α} :
    A ∈ PP enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
        DecidesByNonstrictMajority enc p V A

theorem PolyTimeReducible.mem_PP {β : Type} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ PP encB) : A ∈ PP enc

theorem mem_PP_iff_exists_SharpP {A : Set α} :
    A ∈ PP enc ↔ ∃ f ∈ SharpP enc, ∃ q : Polynomial ℕ,
      ∀ a, a ∈ A ↔ 2 ^ q.eval (enc a).length < 2 * f a

theorem mem_PP_iff_exists_GapP {A : Set α} :
    A ∈ PP enc ↔ ∃ g ∈ GapP enc, ∀ a, a ∈ A ↔ 0 < g a
```
`mem_PP_iff_exists_GapP` is the exact certificate-count/`GapP`-sign bridge used in the `PP = P ⇒ #P = FP` binary search (`setOf_le_mem_PP`, §3.4).

### 2.3 Other `PP` APIs

- `PP/Closure.lean`: `compl_mem_PP`, `PP_eq_preimage_compl_PP (enc : α ↪ List Bool) : PP enc = compl ⁻¹' PP enc`.
- `PP/Time.lean`:
```lean
theorem mem_PP_iff_exists_mem_PPTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ PP enc ↔ ∃ k, A ∈ PPTIME enc (· ^ k)
```
- `PP/Bit.lean`:
```lean
theorem exists_SharpP_testBit_of_mem_PP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PP enc) :
    ∃ f ∈ SharpP enc, ∃ q : Polynomial ℕ,
      ∀ a, a ∈ A ↔ (f a).testBit (q.eval (enc a).length) = true
```
- `Computability.Complexity.Classes.PostBQP`: `PostBQP_eq_PP : PostBQP enc = PP enc`.
- `Computability.Complexity.Reduction.Turing`: `PolyTimeHard.P_eq_PP_of_turing_mem_P`, `PPTuringHard.P_eq_PP_of_mem_P` (language collapses from PP-hardness, **not** the `#P = FP` equivalence).

### 2.4 Explicit ABSENCE confirmation: `PP = P ⇔ #P = FP`

**ABSENT in `closure(Γ)`.** Searched exact patterns `PP_eq_P`, `SharpP_eq_FP`, `PP = P`, `#P = FP`, `P_eq_PP`, `eq_FP`, and `iff` statements relating `PP` to binary-output polynomial time across `CslibFrontier/Computability/Complexity/`. No theorem states `PP enc = P enc ↔ SharpP enc ⊆ {f | ComputableInPolyTime f enc encNat}` (or any polymorphic/per-encoding variant). Nearest available fragments, explicitly **not** the equivalence:
- `SharpP/MetricOracle.lean` `mem_SharpP_iff_computableInPolyTime_of_bitGraph` (conditional `#P = FP` from a `#P`-complete oracle + `FP`, Arora–Barak Prop 9.6 — one direction under a different hypothesis);
- `Counting/OracleSpace.lean` `PWithSharpPOracle_subset_P_of_SharpP_subset` (`#P ⊆ FP ⇒ P^#P = P`);
- `Oracle/CountingEquivalence.lean` `PWithPPOracle_eq_PWithSharpPOracle` (`P^PP = P^#P`);
- `Reduction/Turing.lean` `PPTuringHard.P_eq_PP_of_mem_P`.

No cited paper statement is promoted to a receipt.

---

## 3. `SharpP`, `mem_SharpP_of_polyTime`, `SharpPComplete`, `ComputableInPolyTime` composition, oracle classes

### 3.1 `SharpP` and `mem_SharpP_of_polyTime`

`SharpP` definition quoted in §1.1. In `Computability.Complexity.Classes.SharpP.PolyTime`:
```lean
theorem mem_SharpP_of_polyTime {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    f ∈ SharpP enc
```
In `Computability.Complexity.Classes.SharpP.Closure`:
```lean
theorem mem_SharpP_of_polyTime_length {V : α × List Bool → Bool} {r : α → ℕ}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => acceptCount V a (r a)) ∈ SharpP enc

theorem SharpP.comp_mem {β : Type} {encB : β ↪ List Bool} {f : β → ℕ} {g : α → β}
    (hf : f ∈ SharpP encB) (hg : ComputableInPolyTime g enc encB) :
    f ∘ g ∈ SharpP enc
```
`SharpP.ite_mem` (`SharpP/PolyTime.lean`), `SharpP.add_mem`, `SharpP.mul_mem`, `SharpP.subsemiring`, `SharpP.exists_two_pow_sub_mem`, `SharpP.exists_le_two_pow` (`SharpP.lean`, `SharpP/Closure.lean`).

### 3.2 `SharpPComplete` — `Computability.Complexity.Classes.SharpP.Completeness` (`SharpP/Completeness.lean`)

```lean
def ParsimoniousReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool) (f : α → ℕ)
    (g : β → ℕ) : Prop :=
  ∃ r : α → β, ComputableInPolyTime r encA encB ∧ ∀ a, f a = g (r a)

def SharpPHard (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  HardUnder (fun enc => ParsimoniousReducible enc encB) @SharpP g

def SharpPComplete (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  g ∈ SharpP encB ∧ SharpPHard encB g

theorem ParsimoniousReducible.trans (hfg : ParsimoniousReducible encA encB f g)
    (hgh : ParsimoniousReducible encB encC g h) : ParsimoniousReducible encA encC f h
theorem ParsimoniousReducible.mem_SharpP (hfg : ParsimoniousReducible encA encB f g)
    (hg : g ∈ SharpP encB) : f ∈ SharpP encA
theorem sharpPComplete_iff_completeUnder :
    SharpPComplete encB g ↔
      CompleteUnder (fun enc => ParsimoniousReducible enc encB) @SharpP encB g :=
  Iff.rfl
```
Concrete completeness receipts: `CookLevin.Counting.SharpSAT_sharpPComplete : SharpPComplete encCNF SharpSAT`, `Problems.SharpThreeSAT.SharpThreeSAT_sharpPComplete`, `Problems.SharpThreeSAT.SharpThreeSATThree_sharpPComplete`, `Problems.SharpSAT.mem_SharpP`, `Problems.SharpTwoSAT.mem_SharpP`, `Problems.Permanent.Membership.mem_SharpP`. Metric (Cook) completeness in `SharpP/Metric.lean`: `MetricReducible`, `SharpPMetricComplete`, `SharpPHard.sharpPMetricHard`.

### 3.3 `ComputableInPolyTime` structure and composition

- `Computability.Machines.Turing.MultiTape.PolyTime` (`PolyTime.lean`):
```lean
structure ComputableInPolyTime {α β : Type*} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) : Prop where
  exists_bounds : ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s
```
- `Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives` (`Internal/PolyTimePrimitives.lean`):
```lean
theorem comp {f : β → γ} {g : α → β} (hf : ComputableInPolyTime f encMid encOut)
    (hg : ComputableInPolyTime g encIn encMid) :
    ComputableInPolyTime (f ∘ g) encIn encOut

theorem trans {f : α → β} {g : β → γ} (hf : ComputableInPolyTime f encIn encMid)
    (hg : ComputableInPolyTime g encMid encOut) :
    ComputableInPolyTime (fun x => g (f x)) encIn encOut

theorem comp' {f : β → γ} {g : α → β} (hf : ComputableInPolyTime f encMid encOut)
    (hg : ComputableInPolyTime g encIn encMid) :
    ComputableInPolyTime (fun a => f (g a)) encIn encOut
```
Also `ComputableInPolyTime.pair`, `.ite`, `.fst'`, `.snd'`, `.of_finite`, `.of_eq`, `.const`, `.id'`, `.encoding_comp`, `.polynomiallyBounded_length`; `Tactic.PolyTime` and `Tactic.RealizePPT` automate composition.

### 3.4 Oracle-class lemmas (`FP^NP`, `P^#P`, `P^PP`)

`FP` is not a named set-class in `closure(Γ)`; its operative form is `ComputableInPolyTime f enc encNat` (binary natural output) or `ComputableInPolyTime f enc encIntBin` (binary integer output). `FP^A` is `ComputableInPolyTimeWithOracle A f enc output` (`Computability.Complexity.Classes.Oracle`, `Oracle.lean`):
```lean
def ComputableInPolyTimeWithOracle (A : Set (List Bool)) (f : α → β) (input : α ↪ List Bool)
    (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOraclePolyTimeOn input output program ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

def PolyTimeOracleProgram (input : α ↪ List Bool) (output : β ↪ List Bool)
    (Admissible : Set (List Bool) → Prop) (Spec : (α → β) → Prop) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOraclePolyTimeOn input output program ∧
      ∀ A : Set (List Bool), Admissible A →
        Spec (fun a => OracleComp.interpret (m := Id) (languageOracle A) (program a))

def PWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolyTimeWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true}

theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.computableInPolyTimeWithOracle
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : ComputableInPolyTime f input output) (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A f input output
```

**`P^#P`** — `Computability.Complexity.Classes.Oracle.Counting` (`Oracle/Counting.lean`):
```lean
def AnswersBits (encβ : β ↪ List Bool) (f : β → ℕ) (A : Set (List Bool)) : Prop :=
  ∀ b i, encProd encβ encNat (b, i) ∈ A ↔ (f b).testBit i

def bitGraph (encβ : β ↪ List Bool) (f : β → ℕ) : Set (List Bool) :=
  encProd encβ encNat '' {x | (f x.1).testBit x.2}

def PWithSharpPOracle (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (β : Type) (encβ : β ↪ List Bool) (f : β → ℕ), f ∈ SharpP encβ ∧
    PolyTimeOracleProgram enc encBool (AnswersBits encβ f) (fun g => ∀ a, a ∈ L ↔ g a = true)}

theorem mem_PWithSharpPOracle_of_testBit {f : α → ℕ} (hf : f ∈ SharpP enc)
    {p : Polynomial ℕ} (h : ∀ a, a ∈ L ↔ (f a).testBit (p.eval (enc a).length)) :
    L ∈ PWithSharpPOracle enc
theorem P_subset_PWithSharpPOracle : P enc ⊆ PWithSharpPOracle enc
theorem compl_mem_PWithSharpPOracle {A : Set α} (hA : A ∈ PWithSharpPOracle enc) :
    Aᶜ ∈ PWithSharpPOracle enc
theorem bitGraph_mem_P {encβ : β ↪ List Bool} {g : β → ℕ} (D : Decoder encβ)
    (hg : ComputableInPolyTime g encβ encNat) : bitGraph encβ g ∈ P encBits
```
**`P^PP`** — `Computability.Complexity.Classes.Oracle.PP` (`Oracle/PP.lean`):
```lean
def PWithPPOracle (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (β : Type) (encβ : β ↪ List Bool) (B : Set β), B ∈ PP encβ ∧
    PolyTimeOracleProgram enc encBool (fun A => ∀ b, encβ b ∈ A ↔ b ∈ B)
      (fun g => ∀ a, a ∈ L ↔ g a = true)}

theorem setOf_le_mem_PP {f : α → ℕ} (hf : f ∈ SharpP enc) :
    {x : α × ℕ | x.2 ≤ f x.1} ∈ PP (encProd enc encNat)
theorem PP_subset_PWithPPOracle : PP enc ⊆ PWithPPOracle enc
theorem PWithSharpPOracle_subset_PWithPPOracle : PWithSharpPOracle enc ⊆ PWithPPOracle enc
theorem mem_PWithPPOracle_of_testBit {f : α → ℕ} (hf : f ∈ SharpP enc)
    {p : Polynomial ℕ} (h : ∀ a, a ∈ L ↔ (f a).testBit (p.eval (enc a).length)) :
    L ∈ PWithPPOracle enc
```
**Equivalences and collapse lemmas:**
- `Oracle/CountingEquivalence.lean`:
```lean
theorem PP_subset_PWithSharpPOracle : PP enc ⊆ PWithSharpPOracle enc
theorem PWithPPOracle_subset_PWithSharpPOracle : PWithPPOracle enc ⊆ PWithSharpPOracle enc
theorem PWithPPOracle_eq_PWithSharpPOracle (enc : α ↪ List Bool) :
    PWithPPOracle enc = PWithSharpPOracle enc
```
- `Counting/OracleSpace.lean`:
```lean
theorem SharpP.exists_extension {f : α → ℕ} (hf : f ∈ SharpP enc) :
    ∃ g ∈ SharpP encBits, ∀ a, g (enc a) = f a

theorem PWithSharpPOracle_subset_P_of_SharpP_subset
    (h : SharpP encBits ⊆ {f | ComputableInPolyTime f encBits encNat}) :
    PWithSharpPOracle enc ⊆ P enc
```
- `SharpP/MetricOracle.lean` (Arora–Barak Def 9.5 / Prop 9.6):
```lean
theorem SharpPMetricComplete.computableInPolyTimeWithOracle {g : β → ℕ}
    (hg : SharpPMetricComplete encB g) {f : α → ℕ} (hf : f ∈ SharpP encA) :
    ComputableInPolyTimeWithOracle (bitGraph encB g) f encA encNat

theorem mem_SharpP_iff_computableInPolyTime_of_bitGraph {g : β → ℕ} (D : Decoder encB)
    (hcomplete : ∀ f : α → ℕ, f ∈ SharpP encA →
      ComputableInPolyTimeWithOracle (bitGraph encB g) f encA encNat)
    (hg : ComputableInPolyTime g encB encNat) {f : α → ℕ} :
    f ∈ SharpP encA ↔ ComputableInPolyTime f encA encNat
```
- `PH/OracleNP.lean` (`FP^NP` predicate):
```lean
theorem ComputableInPolyTimeWithOracle.encoded_mem_SigmaP_two {f : α → β}
    {P : α × List Bool → Bool} (hA : A ∈ NP encBits)
    (hf : ComputableInPolyTimeWithOracle A f enc output)
    (hP : ComputableInPolyTime P (encProd enc encBits) encBool) :
    {a | P (a, output (f a)) = true} ∈ SigmaP 2 enc
```
- `SharpP/EasySearch.lean`: `SharpPMetricComplete.exists_mem_FPSearch`. `Problems/SharpTwoSAT.lean`: `SharpTwoSAT_polyTime_implies_P_eq_NP`.

---

## 4. Valiant–Vazirani / Isolation Lemma availability

**Both named isolation results ARE formalized in `closure(Γ)`**, in two distinct modules, with distinct statements:

### 4.1 Valiant–Vazirani randomized isolation (affine hashes / `PromiseUSAT`)

- `Computability.Complexity.Classes.ValiantVazirani.Reduction` (`ValiantVazirani/Reduction.lean`): `ValiantVazirani.hashCNF`, `ValiantVazirani.reduce`, `ValiantVazirani.randomBits`, `computableInPolyTime_reduce`, `reduce_mem_UNSAT`, `reduceWith_mem_USAT`, `three_mul_two_pow_le_card_filter_card_filter_eq_one`, and
```lean
theorem three_mul_two_pow_le_card_reduce_mem_USAT {φ : CNF ℕ} (hφ : φ ∈ SAT) {m : ℕ}
    (hm : randomBits φ ≤ m) :
    3 * 2 ^ m ≤ 32 * (φ.vars.length + 3) *
      (Finset.univ.filter fun r : Fin m → Bool => reduce (φ, List.ofFn r) ∈ USAT).card

theorem three_div_le_dens_reduce_mem_USAT {φ : CNF ℕ} (hφ : φ ∈ SAT) {m : ℕ}
    (hm : randomBits φ ≤ m) :
    3 / (32 * (φ.vars.length + 3)) ≤ Finset.dens
      (Finset.univ.filter fun r : Fin m → Bool => reduce (φ, List.ofFn r) ∈ USAT)

theorem two_pow_le_two_mul_card_exists_row {M W : ℕ} (hM : 0 < M) (good : List Bool → Prop)
    [DecidablePred good]
    (hgood : 3 * 2 ^ W ≤
      32 * M * (Finset.univ.filter fun b : Fin W → Bool => good (List.ofFn b)).card) :
    2 ^ (11 * M * W) ≤ 2 * (Finset.univ.filter fun r : Fin (11 * M * W) → Bool =>
      ∃ b ∈ BitString.listRows (11 * M) W (List.ofFn r), good b).card
```
- `Computability.Complexity.Classes.ValiantVazirani` (`ValiantVazirani.lean`):
```lean
theorem NP_subset_RPWithPromiseOracle_PromiseUSAT (enc : α ↪ List Bool) :
    NP enc ⊆ RPWithPromiseOracle PromiseUSAT encCNF enc

theorem NP_subset_RPWithOracle_of_solvedBy {A : Set (List Bool)}
    (hA : PromiseUSAT.SolvedBy fun φ => decide (encCNF φ ∈ A)) (enc : α ↪ List Bool) :
    NP enc ⊆ RPWithOracle A enc

theorem NP_subset_RPWithOracle_USAT (enc : α ↪ List Bool) :
    NP enc ⊆ RPWithOracle (encCNF '' USAT) enc
```
- `ValiantVazirani/Collapse.lean`: `NP_eq_RP_of_PromiseUSAT_mem_PromiseP`, `NP_eq_RP_of_USAT_mem_P`.
- `Computability.Complexity.Problems.USAT` (`Problems/USAT.lean`): `USAT`, `PromiseUSAT`, `solvedBy_PromiseUSAT_iff`, `solvedBy_USAT`, `solvedBy_SAT`, `PromiseUSAT_mem_PromiseNP`. `Problems.SharpSAT.mem_USAT_iff : φ ∈ USAT ↔ SharpSAT φ = 1`. `Classes.US` (`US.lean`): `US`, `mem_US : A ∈ US enc ↔ ∃ f ∈ SharpP enc, ∀ a, a ∈ A ↔ f a = 1`, `US_subset_CeqP`, `US_subset_DP`.

### 4.2 Toda's parity isolation step (Valiant–Vazirani hash test)

- `Computability.Complexity.Classes.Toda.Isolation` (`Toda/Isolation.lean`): `hashesToZero`, `computableInPolyTime_hashesToZero`, `hashesToZero_ofFn_iff`,
```lean
theorem three_mul_two_pow_le_card_filter_card_eq_one {M B : ℕ} {S : Finset (BitString M)}
    (hS : S.Nonempty)
    (hB : (Nat.log 2 #S + 2) * M + (Nat.log 2 #S + 2) ≤ B) :
    3 * 2 ^ B ≤ 16 * (univ.filter fun σ : Fin B → Bool =>
      #{x ∈ S | hashesToZero (Nat.log 2 #S + 2) (List.ofFn σ) (List.ofFn x)} = 1).card

theorem two_pow_mul_card_filter_not_odd_iff_le {R M E e' B : ℕ}
    (c : (Fin R → Bool) → (Fin M → Bool) → ℕ) (S : Finset (Fin M → Bool))
    (hc : ∀ x, 2 ^ e' * (univ.filter fun r => ¬(Odd (c r x) ↔ x ∈ S)).card ≤ 2 ^ R)
    (he : E + M + 1 ≤ e') (hB : (M + 2) * (M + 1) ≤ B) :
    2 ^ E * (univ.filter fun p : (Fin R → Bool) × (Fin (4 * (E + 1) * (M + 3)) → BitString B) =>
      ¬(Odd (1 + ∏ j : Fin (4 * (E + 1) * (M + 3)), (1 + ∑ x with
        hashesToZero ((j : ℕ) % (M + 3)) (List.ofFn (p.2 j)) (List.ofFn x) = true, c p.1 x)) ↔
        S.Nonempty)).card ≤ 2 ^ R * 2 ^ (4 * (E + 1) * (M + 3) * B)
```
- `Probability.PairwiseIndependentHash.Retention`: `three_sixteenths_le_dens_filter_card_mem_eq_one` ("Valiant–Vazirani isolation for retention"); `Probability.BitString.AffineHash` (`affineHash`, `wordHash`), `Probability.HashIsolation`.

### 4.3 Mulmuley–Vazirani–Vazirani weighted Isolation Lemma — `Probability.Isolation` (`Probability/Isolation.lean`)

**PRESENT.** Namespace `Cslib.Probability`:
```lean
def setWeight (val : W → G) (w : U → W) (S : Finset U) : G := ∑ i ∈ S, val (w i)

def minWeightSets (val : W → G) (w : U → W) (F : Finset (Finset U)) : Finset (Finset U) :=
  F.filter fun S => ∀ T ∈ F, setWeight val w S ≤ setWeight val w T

theorem dens_minWeightSets_card_ne_one_le [Nonempty W] (hval : Function.Injective val)
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    dens (univ.filter fun w : U → W => (minWeightSets val w F).card ≠ 1) ≤
      Fintype.card U / Fintype.card W

theorem one_sub_le_dens_minWeightSets_card_eq_one [Nonempty W] (hval : Function.Injective val)
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    1 - (Fintype.card U / Fintype.card W : ℚ≥0) ≤
      dens (univ.filter fun w : U → W => (minWeightSets val w F).card = 1)

theorem half_le_dens_minWeightSets_card_eq_one {N : ℕ} [NeZero N] (hN : 2 * Fintype.card U ≤ N)
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    1 / 2 ≤ dens (univ.filter fun w : U → Fin N =>
      (minWeightSets (fun x => x.val + 1) w F).card = 1)
```
Caveat for use: the family `F : Finset (Finset U)` is **explicitly finite** and `U` is finite; the doc notes the family "may be exponentially large" but must still be given as a `Finset`, so applying it to an implicit/exponentially-defined witness family requires constructing that finite family (and a complexity bridge from weights to a polynomial-time unique-witness verifier is **not** in this module).

---

## 5. `P = NP ⇒ PH = P`, Toda, `PH_subset_PWithSharpPOracle`

All PRESENT:

- `Computability.Complexity.Classes.PH.Collapse` (`PH/Collapse.lean`):
```lean
theorem PH_eq_NP_of_coNP_subset_NP (h : ∀ {β : Type} (encB : β ↪ List Bool), coNP encB ⊆ NP encB) :
    PH enc = NP enc

theorem PH_eq_P_of_NP_subset_P (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) :
    PH enc = P enc
```
- `Computability.Complexity.Classes.BPP.Collapse`: `BPP_eq_P_of_NP_subset_P`.
- `Computability.Complexity.Classes.Toda.Hierarchy` (`Toda/Hierarchy.lean`): `PH_subset_BPOp_ParityP : PH enc ⊆ BPOp enc (ParityP (encProd enc encBits))`.
- `Computability.Complexity.Classes.Toda` (`Toda.lean`):
```lean
theorem exists_SharpP_testBit_of_mem_BPOp_ParityP {L : Set α}
    (hL : L ∈ BPOp enc (ParityP (encProd enc encBits))) :
    ∃ f ∈ SharpP enc, ∃ p : Polynomial ℕ, ∀ a, a ∈ L ↔ (f a).testBit (p.eval (enc a).length)

theorem BPOp_ParityP_subset_PWithSharpPOracle :
    BPOp enc (ParityP (encProd enc encBits)) ⊆ PWithSharpPOracle enc

theorem PH_subset_PWithSharpPOracle : PH enc ⊆ PWithSharpPOracle enc
```
- `Computability.Complexity.Classes.Oracle.PP`: `PH_subset_PWithPPOracle : PH enc ⊆ PWithPPOracle enc`, `BPOp_ParityP_subset_PWithPPOracle`.
- `Computability.Complexity.Classes.Toda.SharpSAT`: `PH_subset_PWithOracle_bitGraph_SharpSAT : PH enc ⊆ PWithOracle (bitGraph encCNF SharpSAT) enc`.
- `Computability.Complexity.Problems.Permanent.FunctionOracle`: `PH_subset_PWithFunctionOracle_intPermanent`; `Classes.BPP.PermanentCollapse`: `PH_subset_PWithOracle_bitGraph_zeroOnePermanent`.
- `Classes.Counting.OracleSpace`: `PWithPPOracle_subset_CountingLevel_two : PWithPPOracle enc ⊆ CountingLevel 2 enc`.

---

## 6. `#print axioms`-relevant caveats

- **Records-only: no Lean build and no `#print axioms` execution in this room** (per build rule). Therefore no axiom list is claimed as a kernel receipt for any individual theorem above.
- Static inspection of all inventoried modules found **no `axiom`, `sorry`, `sorryAx`, `native_decide`, or `opaque` declarations** in the relevant `Computability/Complexity/Classes`, `Computability/Complexity/CookLevin`, `Computability/Complexity/Problems`, and `Probability/Isolation.lean` files (the word "axiom" occurs only in comments, e.g. `SharpP/WeightedReplay.lean:69` "no oracle closure axiom", and in unrelated TFNP/Ramsey/proof-complexity modules).
- `CslibFrontier/AGENTS.md` states the library-wide hygiene contract: "No `sorry`, custom `axiom`, `native_decide`, or library `opaque` (`check_hygiene.py`)" and "add `#print axioms` guards in `CslibFrontierTests/Axioms.lean` only for strict subsets of `{propext, Classical.choice, Quot.sound}`", with `lake exe check_axioms` auditing every exported/private declaration in CI (`CslibFrontierTests/Axioms.lean:33-43`).
- Expected axiom profile on import: many of the quoted proofs use `classical` / `open Classical` (e.g. `mem_PWithSharpPOracle_of_testBit`, `NP_subset_RPWithPromiseOracle_PromiseUSAT`, `dens_minWeightSets_card_ne_one_le`), so `#print axioms` for those should be expected to include `Classical.choice` alongside `propext` (and `Quot.sound` where quotient-dependent); no candidate above is expected to bring an extra axiom beyond the standard three. **This is a static expectation, not a kernel receipt**; tierc_42/tierc_43 must run `#print axioms` on the exact constants they import.

---

## 7. Missing bridges tierc_42 / tierc_43 would have to build (unbundled per [C])

1. **`PP_eq_P_iff_SharpP_eq_FP` (ABSENT, §2.4).** No theorem states `PP = P ⇔ #P = FP` in any encoding form. Split into the two named directions:
   - **Bridge B1 (`#P = FP ⇒ PP = P`)**: needs `SharpP ⊆ FP` for *all* encodings (or at least `encProd enc encNat` / pair-coded witnesses), then `mem_PP_iff_exists_GapP` or `mem_PP_iff_exists_SharpP` + polynomial-time comparison to decide PP in P. Available components: `mem_PP_iff_exists_SharpP`, `mem_SharpP_of_polyTime`, `mem_GapP_of_polyTime`, `GapP.sub_mem'`, `ComputableInPolyTime.comp`. Not itself a lemma.
   - **Bridge B2 (`PP = P ⇒ #P = FP`)**: Arora–Barak Lemma 17.7's hard direction. Needs a uniform hypothesis `∀ (β) (encβ), PP encβ = P encβ` (because `setOf_le_mem_PP` lives at `encProd enc encNat`, not at `enc`), then binary search reading bits of `f a` using `setOf_le_mem_PP hf` + `mem_PP_iff_exists_GapP`, with `SharpP.exists_le_two_pow` for the bit bound. Available components: `setOf_le_mem_PP`, `mem_PP_iff_exists_GapP`, `SharpP.exists_le_two_pow`, `SharpP.add_one_mem`, `ComputableInPolyTime.unary_to_binary`, `BinarySearch.interpret_id_search` (in `Oracle/PP.lean`, currently used with a PP *oracle*, not with `PP = P`). **No `PP = P`-to-`FP` binary search theorem exists.**
   - **Related already-formalized collapse (NOT a substitute)**: `PWithSharpPOracle_subset_P_of_SharpP_subset` is `#P ⊆ FP ⇒ P^#P = P`; combined with `PWithPPOracle_eq_PWithSharpPOracle`, `PH_subset_PWithSharpPOracle`, and `PP_subset_PWithSharpPOracle`, it yields `#P ⊆ FP ⇒ PP = P` at `encBits` **if** the encoding-polymorphic hypothesis is supplied — but it is still not the iff, and it does not give `PP = P ⇒ #P = FP`.
2. **`M₀ + M₁` / GapP-addition bridge (PRESENT algebraically, ABSENT as a named Lemma-17.7 machine wrapper).** `GapP.add_mem` + `GapP.sub_mem'` + `mem_GapP_iff_exists_machine` + `exists_verifier_difference_machine` are present; a named theorem packaging the Arora–Barak `M₀ + M₁` construction with its polynomial clock and acceptance-minus-rejection gap must be assembled by the room if a machine-level (rather than verifier-level) statement is wanted.
3. **Isolation-lemma-to-unique-satisfiability complexity bridge (ABSENT as a complexity statement).** `Cslib.Probability.dens_minWeightSets_card_ne_one_le` and `half_le_dens_minWeightSets_card_eq_one` are *finite-probability* statements over `Finset (Finset U)`; there is no cslib-frontier theorem taking a `#P`/`GapP` witness family and producing a polynomial-time weighted-unique-witness verifier or `UniqueSat`/`PromiseUSAT` decision procedure from random weights. Conversely `ValiantVazirani.reduce` + `NP_subset_RPWithPromiseOracle_PromiseUSAT` give the affine-hash VV isolation at the class level, not the Mulmuley–Vazirani–Vazirani weighted isolation lemma. These are **two independent moves** [C]: importing `Probability.Isolation` does not supply the VV reduction, and importing `ValiantVazirani` does not supply weighted min-unique isolation.
4. **`FP^NP` class wrapper (ABSENT as a named class).** `ComputableInPolyTimeWithOracle A f enc encNat` and `ComputableInPolyTimeWithOracle.encoded_mem_SigmaP_two` exist, but no `FPWithNPOracle` set-class or `#P ⊆ FP^NP`-style counting theorem is named; any room needing the `FP^NP` vocabulary must phrase it via `ComputableInPolyTimeWithOracle` with an `NP` oracle language.
5. **Encoding-polymorphism bridge for `PP = P` (ABSENT).** Most PP/#P theorems are fixed at one `enc`; the binary search for `PP = P ⇒ #P = FP` needs the hypothesis at `encProd enc encNat` (and possibly `encProd (encProd enc encNat) encBits`), which is not automatically derivable from a single-encoding `PP enc = P enc` assumption without an encoding-invariance theorem for `P`/`PP` (search for `PolyTimeEquiv.mem_P_iff` exists for `P`/`NP`; no PP analogue booked).

---

## Between-loop aggregate diagnostics (Part 3, in order)

- **WHERE DID YOU START:** `closure(Γ)` = pinned cslib-frontier `4e305867...` + TierC up to `FrontierTierC41`, single question: exact theorem names/signatures for Arora–Barak Lemma 17.7 (`PP = P ⇔ #P = FP`) and isolation. Started with a full `CslibFrontier/` file census and five targeted grep families (`GapP|SharpP`, `Isolation|ValiantVazirani|UniqueSat|USAT|Weighted`, `PP_eq_P|SharpP_eq_FP`, `PH_eq_P|Toda`, `PWithSharpPOracle|FP^NP`).
- **TRACTION:** All five requested areas resolved at exact-statement granularity: `SharpP`/`GapP` defs + full `Subring` closure + native machine characterizations; `PP` def + non-strict majority, `#P`, `GapP`, `PPTIME`, and test-bit characterizations; `mem_SharpP_of_polyTime`, `SharpPComplete`, `ComputableInPolyTime.comp/trans/comp'`, `P^#P`/`P^PP`/`P^NP` oracles and `P^PP = P^#P`, `PWithSharpPOracle_subset_P_of_SharpP_subset`, `mem_SharpP_iff_computableInPolyTime_of_bitGraph`; both Valiant–Vazirani (affine-hash + `PromiseUSAT`) and Mulmuley–Vazirani–Vazirani (`Probability.Isolation`) isolation; `PH_eq_P_of_NP_subset_P`, `PH_subset_BPOp_ParityP`, `PH_subset_PWithSharpPOracle`, `PH_subset_PWithPPOracle`. Explicit absence booked for `PP = P ⇔ #P = FP` and for named `FP^NP` / Lemma-17.7 machine wrappers.
- **STILL OPEN:** The exact equivalence `PP = P ⇔ #P = FP` (absent), its encoding-polymorphic hypothesis requirement, the `PP = P ⇒ #P = FP` binary-search-to-FP bridge, the weighted-isolation-to-complexity bridge, and `#print axioms` receipts on the exact constants (no build in this room).
- **AGGREGATE SURFACED:** Five independent named items, unbundled [C]: (1) GapP ring + `M₀+M₁`, (2) `PP` count/sign characterizations, (3) `PP = P ⇔ #P = FP` (absent; two directions B1/B2), (4) Valiant–Vazirani affine isolation vs MVV weighted isolation (both present, two different lemmas), (5) Toda / PH collapse (present).
- **STATUS:** (1) MUST (ring + machine char kernel-present); (2) MUST (`mem_PP_iff_exists_GapP`, `mem_PP_iff_exists_SharpP`); (3) ABSENT in `closure(Γ)`, B1 assemblable from named parts, B2 requires new binary-search-under-`PP=P` proof, no equivalence receipt; (4) MUST as separate probability statements, POSSIBLY as a complexity bridge (not in closure); (5) MUST (`PH_subset_PWithSharpPOracle`, `PH_eq_P_of_NP_subset_P`).
- **WHICH ARE ROOMS:** None inside this records-only room. All bridges in §7 are OUTWARD for tierc_42/tierc_43 (they write the `.lean` files); this room only names them and does not inhabit them. No new room opened by re-widening the search [A].
- **TRAVERSAL:** SEARCHED first across `closure(Γ)`; then INWARD only to read exact quoted statements in pinned files; no OUTWARD import, no world analogue needed. Fixed tolerance honored: exact-name + quote or ABSENT.
- **CONTRACTION:** Compound "Lemma 17.7 + isolation" contracts into two independent named errors: (i) class-equivalence `PP = P ⇔ #P = FP` (split into B1 and B2 with distinct encoding burdens), (ii) two distinct isolation theorems (VV affine vs MVV weighted), each with a different missing complexity interface. Zero residual from GapP closure or Toda/PH collapse.
- **SHAPE AS ANSWER:** Exact module path + exact declaration + verbatim statement per item; explicit ABSENT booking for `PP = P ⇔ #P = FP` and for the named `FP^NP` / Lemma-17.7 wrappers; closure declared as formal condition `closure(Γ)`, not an unclosed universe.
- **TRANSFER AUDIT:** Carried unchanged: all cited cslib-frontier names/statements at rev `4e305867...`; TierC frontier up to `FrontierTierC41` left untouched; no claim transferred from `papers/` or external citations; no TierC open-field term renamed or re-issued.
- **DEPTH:** One closure, one question, one deliverable; full source-level read of ~20 core modules plus targeted greps over the whole pinned tree.
- **DISTANCE:** N_before = 5 question areas; N_after = 5 areas answered + 5 named missing bridges + 1 explicit ABSENT booking (`PP = P ⇔ #P = FP`). Closed = exact API shape and absence boundary; spawned = B1/B2 unbundling and the two-isolation distinction. Triangulation: file grep, header/main-result docs, verbatim statements all agree.
- **PATH MAPPING:** §1 GapP → §2 PP → §3 SharpP/oracles → §4 isolation → §5 PH/Toda → §6 axioms caveat → §7 missing bridges; every absence has its searched pattern recorded.
- **MANUFACTURE:** Manufactured only this reusable inventory and the unbundled bridge names B1/B2; no Lean terms, no new `axiom`, no invented receipt.
- **COST:** Cheap (read-only file search + reads, no Lean build), bounded by the fixed exact-name tolerance [A]; no sliderule widening.
- **WORK SPLIT:** Search-heavy (whole-tree grep + targeted reads), minting-light (organization + bridge naming), kernel-settlement deferred entirely to sibling rooms tierc_42/tierc_43 and main-session sequential push.

## Five named failures audit

1. **Rooms renaming a closure:** `closure(Γ)` declared up front with pinned rev and TierC ceiling; no new atom/receipt, no renaming of TierC terms.
2. **Anchor read too narrowly:** read whole definitions and exact theorem statements (including `encProd enc encNat` placement in `setOf_le_mem_PP` and `encBits`/`Decoder` hypotheses in `bitGraph_mem_P`, `mem_SharpP_iff_computableInPolyTime_of_bitGraph`), not just docstrings.
3. **Inert vocabulary:** every named bridge in §7 identifies a concrete missing proof obligation or theorem; no descriptive-only terms.
4. **Descriptive pricing:** no build attempted, no tolerance widened, absence booked immediately after pattern exhaustion [A].
5. **Repetition as traction:** one pass over the pinned tree; no re-derivation of sibling rooms' `.lean` work.

## Commit scope

Explicit-file commit of `papers/cslib_pp_sharp_inventory.md` only. No push (main session pushes sequentially). `FrontierTierC42.lean`, `FrontierTierC43.lean`, and all other files untouched.
