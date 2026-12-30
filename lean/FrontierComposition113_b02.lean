/-
  ROOM composition_113 -- BATCH b02: REPAIRED C1, KERNEL-CLEAN C2, AND NEW C3.
  Three NEW cross-field compositions from the 90 `network_circuit_transfer = true`
  fields, none repeating the 14 `derivation_combination_attempts` of
  `papers/bridge_import_111.json`.

  SOLE IN-REPO IMPORT: FrontierThreshold110 (EXIT=0 receipt `227e6531`).
  Fixed sliderule [A]: 3 x 180 s per batch, 2 batches declared before first
  compile; b01 booked `refusal_runtime_budget_113_b01` at 3/3 EXIT=1 with NO
  4th compile, so the repaired C1 is kernel-tested here under b02's own
  declared 3 x 180 s budget. Serialized slot -Owner composition-113. Kernel
  grade EXIT=0, every `#print axioms` strictly within [propext,
  Classical.choice, Quot.sound], 0 sorryAx, 0 sorry/admit/axiom/native_decide
  constants in code.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma113b02 :=
  FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 :=
  FrontierTierC49.ClosureGamma49, witnessed by closureGamma113b02 with no added
  constant. Outside closure(Gamma113) the universe is unclosed, a compound of ∞;
  no statement about it is asserted.

  ANTI-ALIAS: no `def Foo := OrderPredicate110`, `PPSubsetPCeqP48`,
  `HalfCertShape k`, `PPEqP43`, `thresholdComparisonEQ49`,
  `ExactEqualityFromCode56`. Every composition operand below is a field-native
  ordinary term from the 90-field network↔circuit pool. No smuggled hAbs/hPP
  as a hypothesis of an unconditional bridge; no unconditional P=NP or P!=NP.
-/
import FrontierThreshold110

namespace FrontierComposition113_b02

open FrontierThreshold110
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for batch b02. -/
def ClosureGamma113b02 : Prop :=
  FrontierThreshold110.ClosureGamma110

/-- WITNESS OF `ClosureGamma113b02`: no hypothesis, no added constant. -/
theorem closureGamma113b02 : ClosureGamma113b02 :=
  FrontierThreshold110.closureGamma110

end ClosureDeclaration

section SharedFieldWitnesses

/-- Field-neutral finite witness pair on `CNF ℕ`, built from literal polarity
    only. Identical syntactic clause lengths (2) and identical variable sets
    (`range n`), radically different `#SAT` multiplicities. -/
def tautClause113 (v : ℕ) : Clause ℕ := [(v, true), (v, false)]
def forceClause113 (v : ℕ) : Clause ℕ := [(v, true), (v, true)]

def tautFamily113 (n : ℕ) : CNF ℕ := (List.range n).map tautClause113
def forceFamily113 (n : ℕ) : CNF ℕ := (List.range n).map forceClause113

theorem tautFamily113_succ (n : ℕ) :
    tautFamily113 (n + 1) = tautFamily113 n ++ [tautClause113 n] := by
  simp [tautFamily113, List.range_succ]

theorem forceFamily113_succ (n : ℕ) :
    forceFamily113 (n + 1) = forceFamily113 n ++ [forceClause113 n] := by
  simp [forceFamily113, List.range_succ]

theorem mem_vars_tautFamily113 (n v : ℕ) :
    v ∈ (tautFamily113 n).vars ↔ v < n := by
  simp [tautFamily113, CNF.vars, tautClause113]

theorem mem_vars_forceFamily113 (n v : ℕ) :
    v ∈ (forceFamily113 n).vars ↔ v < n := by
  simp [forceFamily113, CNF.vars, forceClause113]

theorem varsToFinset_tautFamily113 (n : ℕ) :
    (tautFamily113 n).vars.toFinset = Finset.range n := by
  ext v
  simp [mem_vars_tautFamily113]

theorem varsToFinset_forceFamily113 (n : ℕ) :
    (forceFamily113 n).vars.toFinset = Finset.range n := by
  ext v
  simp [mem_vars_forceFamily113]

theorem numVars_tautFamily113 (n : ℕ) : (tautFamily113 n).numVars = n := by
  rw [CNF.numVars, varsToFinset_tautFamily113]
  simp

theorem tautClause113_eval (v : ℕ) (σ : ℕ → Bool) :
    Clause.eval σ (tautClause113 v) = true := by
  cases σ v <;> simp [tautClause113, Literal.eval]

theorem tautFamily113_eval (n : ℕ) (σ : ℕ → Bool) :
    CNF.eval σ (tautFamily113 n) = true := by
  simp [tautFamily113, CNF.eval_eq_true_iff, tautClause113_eval]

theorem forceClause113_eval_iff (v : ℕ) (σ : ℕ → Bool) :
    Clause.eval σ (forceClause113 v) = true ↔ σ v = true := by
  simp [forceClause113, Literal.eval]

theorem forceFamily113_eval_iff (n : ℕ) (σ : ℕ → Bool) :
    CNF.eval σ (forceFamily113 n) = true ↔ ∀ v < n, σ v = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h v hv
    have hc : Clause.eval σ (forceClause113 v) = true :=
      h _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
    exact (forceClause113_eval_iff v σ).1 hc
  · intro h c hc
    rcases List.mem_map.mp hc with ⟨v, hv, rfl⟩
    exact (forceClause113_eval_iff v σ).2 (h v (List.mem_range.mp hv))

/-- `SharpSAT (tautFamily113 n) = 2^n`: full multiplicity. -/
theorem sharpSAT_tautFamily113 (n : ℕ) : SharpSAT (tautFamily113 n) = 2 ^ n := by
  unfold SharpSAT CNF.modelCount
  have hfilter :
      (Finset.univ.filter fun τ : (tautFamily113 n).vars.toFinset → Bool =>
        CNF.eval ((tautFamily113 n).extendAssignment τ) (tautFamily113 n) = true)
        = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro τ _
    exact tautFamily113_eval n _
  rw [hfilter]
  change Fintype.card ((tautFamily113 n).vars.toFinset → Bool) = 2 ^ n
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [varsToFinset_tautFamily113]
  simp

/-- `SharpSAT (forceFamily113 n) = 1`: forcing every variable to `true`. -/
theorem sharpSAT_forceFamily113 (n : ℕ) : SharpSAT (forceFamily113 n) = 1 := by
  rw [SharpSAT, CNF.modelCount_eq_one_iff]
  refine ⟨fun _ => true, (forceFamily113_eval_iff n _).2 (fun _ _ => rfl), ?_⟩
  intro τ hτ v hv
  have hv' : v < n := (mem_vars_forceFamily113 n v).1 hv
  exact (forceFamily113_eval_iff n τ).1 hτ v hv'

theorem succ_le_two_pow_113 : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
      rw [pow_succ]
      have := succ_le_two_pow_113 (n + 1) (by omega)
      omega

end SharedFieldWitnesses

/-! ## C1 (repaired) — Graph theory × Network science × Computer communications
  Field-native mechanisms: literal-incidence adjacency (Graph theory), unit
  variable / unit clause-demand / large incidence capacity matrix (Network
  science), source–sink min-cut bottleneck (Computer communications).
  Effect cast (Fig 6 :30): adjacency → capacity → min-cut → circuit query
  topology (C14/C31/C40/C46). Typed bond: ADJACENCY-INDUCED CAPACITY-CUT
  BOND, NOT `EXCHANGEABLE-CURRENCY-BOND66`. -/

section CompositionC1

structure CapNet113 where
  nodeCount : ℕ
  cap : ℕ → ℕ → ℕ

def src113 : ℕ := 0
def snk113 (N : CapNet113) : ℕ := N.nodeCount - 1

def validCuts113 (N : CapNet113) : Finset (Finset ℕ) :=
  (Finset.powerset (Finset.range N.nodeCount)).filter
    (fun S => src113 ∈ S ∧ snk113 N ∉ S)

def cutCap113 (N : CapNet113) (S : Finset ℕ) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ (Finset.range N.nodeCount) \ S, N.cap u v

def minCut113 (N : CapNet113) : ℕ :=
  if h : (validCuts113 N).Nonempty then
    ((validCuts113 N).image (cutCap113 N)).min' (h.image (cutCap113 N))
  else 0

theorem minCut113_le_cutCap113 (N : CapNet113) {S : Finset ℕ}
    (hS : S ∈ validCuts113 N) : minCut113 N ≤ cutCap113 N S := by
  unfold minCut113
  split_ifs with h
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)
  · exact (h ⟨S, hS⟩).elim

/-- Assignment-capacity network: `s → var` unit capacity, `var → clause`
    incidence capacity `m + 1`, `clause → t` unit demand. Uses `List.getD`
    so no partial-index proofs are needed in the capacity condition. -/
def assignNet113 (C : CNF ℕ) : CapNet113 where
  nodeCount := 2 + C.numVars + C.length
  cap u v :=
    if u = src113 then
      if ∃ i < C.numVars, v = 1 + i then 1 else 0
    else if ∃ i < C.numVars, ∃ j < C.length,
        u = 1 + i ∧ v = 1 + C.numVars + j ∧
        (C.getD j []).any (fun l => l.1 = C.distinctVars.getD i 0) then C.length + 1
    else if ∃ j < C.length, u = 1 + C.numVars + j then
      if v = 1 + C.numVars + C.length then 1 else 0
    else 0

def sinkSideCut113 (C : CNF ℕ) : Finset ℕ :=
  (Finset.range (2 + C.numVars + C.length)).erase (1 + C.numVars + C.length)

theorem mem_sinkSideCut113 (C : CNF ℕ) (u : ℕ) :
    u ∈ sinkSideCut113 C ↔
      u < 2 + C.numVars + C.length ∧ u ≠ 1 + C.numVars + C.length := by
  unfold sinkSideCut113
  rw [Finset.mem_erase, Finset.mem_range]
  tauto

theorem cap_assignNet_src (C : CNF ℕ) (v : ℕ) :
    (assignNet113 C).cap src113 v =
      if ∃ i < C.numVars, v = 1 + i then 1 else 0 := by
  simp [assignNet113, src113]

theorem cap_assignNet_sink (C : CNF ℕ) (u : ℕ) :
    (assignNet113 C).cap u (1 + C.numVars + C.length) =
      if ∃ j < C.length, u = 1 + C.numVars + j then 1 else 0 := by
  unfold assignNet113 src113
  dsimp only
  by_cases h0 : u = 0
  · subst u
    have h1 : ¬ ∃ i < C.numVars, 1 + C.numVars + C.length = 1 + i := by
      rintro ⟨i, hi, heq⟩
      omega
    have h2 : ¬ ∃ j < C.length, 0 = 1 + C.numVars + j := by
      rintro ⟨j, hj, heq⟩
      omega
    simp [h1, h2]
  · simp only [h0, ↓reduceIte]
    by_cases hi : ∃ i < C.numVars, ∃ j < C.length,
        u = 1 + i ∧ (1 + C.numVars + C.length) = 1 + C.numVars + j ∧
        (C.getD j []).any (fun l => l.1 = C.distinctVars.getD i 0)
    · rcases hi with ⟨i, hi, j, hj, hu, heq, hany⟩
      omega
    · simp only [hi, ↓reduceIte]

theorem srcCut_valid113 (C : CNF ℕ) : {src113} ∈ validCuts113 (assignNet113 C) := by
  simp only [validCuts113, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · simp [src113, assignNet113]
  constructor
  · simp
  · simp only [snk113, assignNet113, Finset.mem_singleton, src113]
    have hs : 2 + C.numVars + C.length - 1 = 1 + C.numVars + C.length := by omega
    rw [hs]
    omega

theorem sinkSideCut_valid113 (C : CNF ℕ) :
    sinkSideCut113 C ∈ validCuts113 (assignNet113 C) := by
  simp only [validCuts113, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · simpa [sinkSideCut113, assignNet113] using
      (Finset.erase_subset (1 + C.numVars + C.length)
        (Finset.range (2 + C.numVars + C.length)))
  · rw [mem_sinkSideCut113]
    change 0 < 2 + C.numVars + C.length ∧ 0 ≠ 1 + C.numVars + C.length
    constructor <;> omega
  · intro hmem
    rw [mem_sinkSideCut113] at hmem
    have hs : snk113 (assignNet113 C) = 1 + C.numVars + C.length := by
      simp [snk113, assignNet113]
      omega
    rw [hs] at hmem
    exact hmem.2 rfl

theorem srcCutCap113 (C : CNF ℕ) :
    cutCap113 (assignNet113 C) {src113} = C.numVars := by
  unfold cutCap113
  change (∑ u ∈ {src113}, ∑ v ∈ (Finset.range (2 + C.numVars + C.length)) \ {src113},
      (assignNet113 C).cap u v) = C.numVars
  rw [Finset.sum_singleton]
  simp_rw [cap_assignNet_src]
  have hset :
      (Finset.range (2 + C.numVars + C.length)).filter
          (fun v => ∃ i < C.numVars, v = 1 + i)
        = (Finset.range C.numVars).image (fun i => 1 + i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨by omega, i, hi, rfl⟩
  have hsum :
      ∑ v ∈ (Finset.range (2 + C.numVars + C.length)) \ {src113},
        (if ∃ i < C.numVars, v = 1 + i then 1 else 0)
      = ((Finset.range (2 + C.numVars + C.length)).filter
          (fun v => ∃ i < C.numVars, v = 1 + i)).card := by
    rw [← Finset.sum_filter]
    have hEq :
        ((Finset.range (2 + C.numVars + C.length)) \ {src113}).filter
            (fun v => ∃ i < C.numVars, v = 1 + i)
          = (Finset.range (2 + C.numVars + C.length)).filter
            (fun v => ∃ i < C.numVars, v = 1 + i) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
        Finset.mem_singleton, src113]
      constructor
      · rintro ⟨⟨hv, hv0⟩, h⟩
        exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩
        refine ⟨⟨hv, ?_⟩, h⟩
        intro heq
        rcases h with ⟨i, hi, hvi⟩
        omega
    rw [hEq]
    simp
  rw [hsum, hset]
  have hinj : Function.Injective (fun i : ℕ => 1 + i) := by
    intro a b h
    exact Nat.add_left_cancel h
  rw [Finset.card_image_of_injective _ hinj]
  simp

theorem sinkSideCutCap113 (C : CNF ℕ) :
    cutCap113 (assignNet113 C) (sinkSideCut113 C) = C.length := by
  have hs : 2 + C.numVars + C.length - 1 = 1 + C.numVars + C.length := by omega
  have hcompl :
      (Finset.range (assignNet113 C).nodeCount) \ sinkSideCut113 C =
        {snk113 (assignNet113 C)} := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range,
      assignNet113, snk113]
    rw [hs, mem_sinkSideCut113]
    constructor
    · rintro ⟨hv, hnot⟩
      by_contra hne
      exact hnot ⟨hv, hne⟩
    · intro hv
      subst hv
      refine ⟨by omega, ?_⟩
      intro hne
      exact hne.2 rfl
  unfold cutCap113
  rw [hcompl]
  simp only [Finset.sum_singleton]
  have hsnk : snk113 (assignNet113 C) = 1 + C.numVars + C.length := by
    simp [snk113, assignNet113]
    omega
  rw [hsnk]
  simp_rw [cap_assignNet_sink]
  have hset :
      (sinkSideCut113 C).filter (fun u => ∃ j < C.length, u = 1 + C.numVars + j)
        = (Finset.range C.length).image (fun j => 1 + C.numVars + j) := by
    ext u
    simp only [Finset.mem_filter, mem_sinkSideCut113, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, j, hj, rfl⟩
  have hsum :
      ∑ u ∈ sinkSideCut113 C,
        (if ∃ j < C.length, u = 1 + C.numVars + j then 1 else 0)
      = ((sinkSideCut113 C).filter
          (fun u => ∃ j < C.length, u = 1 + C.numVars + j)).card := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum, hset]
  have hinj : Function.Injective (fun j : ℕ => 1 + C.numVars + j) := by
    intro a b h
    exact Nat.add_left_cancel h
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- CAPACITY SATURATION: min-cut ≤ min(#vars, #clauses). -/
theorem assignNet_minCut_le (C : CNF ℕ) :
    minCut113 (assignNet113 C) ≤ min C.numVars C.length := by
  apply le_min
  · calc
      minCut113 (assignNet113 C) ≤ cutCap113 (assignNet113 C) {src113} :=
        minCut113_le_cutCap113 _ (srcCut_valid113 C)
      _ = C.numVars := srcCutCap113 C
  · calc
      minCut113 (assignNet113 C) ≤ cutCap113 (assignNet113 C) (sinkSideCut113 C) :=
        minCut113_le_cutCap113 _ (sinkSideCut_valid113 C)
      _ = C.length := sinkSideCutCap113 C

/-- EXACT COMPOSITION-SPECIFIC FAILING TERM (C1, capacity saturation):
    no Boolean test determined by `q ≤ minCut113 (assignNet113 C)` can equal
    `q ≤ SharpSAT C` at ANY fixed degree, at every scale `n ≥ 1`. -/
theorem assignNet_minCut_failing_term (D : CNF ℕ × ℕ → Bool)
    (hD : ∀ C q, D (C, q) = true ↔ q ≤ minCut113 (assignNet113 C)) :
    ∀ n : ℕ, 1 ≤ n →
      D (tautFamily113 n, n + 1) = false ∧ n + 1 ≤ SharpSAT (tautFamily113 n) := by
  intro n hn
  have hcut : minCut113 (assignNet113 (tautFamily113 n)) ≤ n := by
    have hle := assignNet_minCut_le (tautFamily113 n)
    rw [numVars_tautFamily113] at hle
    omega
  have hDval : D (tautFamily113 n, n + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have := (hD (tautFamily113 n) (n + 1)).1 ht
    omega
  refine ⟨hDval, ?_⟩
  rw [sharpSAT_tautFamily113]
  exact succ_le_two_pow_113 n hn

end CompositionC1

/-! ## C2 — VLSI design (series-parallel relay switching network)
  × Graph theory (Kirchhoff spanning-tree multiplicity).
  Effect cast (Fig 6 :30): contact adjacency → series-parallel topology →
  spanning-tree multiplicity → circuit query topology (C3/C14/C31/C46).
  Typed bond: CONTACT-TOPOLOGY / SPANNING-TREE MULTIPLICITY BOND, NOT
  `EXCHANGEABLE-CURRENCY-BOND66`. -/

section CompositionC2

structure RelayContact113 where
  var : ℕ
  normallyOpen : Bool
  deriving DecidableEq

abbrev RelayBank113 := List RelayContact113
abbrev RelayNet113 := List RelayBank113

def relayNetOfCNF113 (C : CNF ℕ) : RelayNet113 :=
  C.map (fun c => c.map (fun l => ⟨l.1, l.2⟩))

/-- Kirchhoff spanning-tree multiplicity of a series-parallel relay network:
    parallel bank of `b` contacts has `b` spanning trees; series composition
    multiplies. Computed on the UNDERLYING UNDIRECTED GRAPH, so contact type
    (normally open vs closed) is erased. -/
def spTau113 : RelayNet113 → ℕ
  | [] => 1
  | b :: rest => b.length * spTau113 rest

theorem spTau113_relayNetOfCNF (C : CNF ℕ) :
    spTau113 (relayNetOfCNF113 C) = (C.map List.length).prod := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
      change spTau113
          (List.map (fun l => (⟨l.1, l.2⟩ : RelayContact113)) c :: relayNetOfCNF113 cs) =
        (c.length :: cs.map List.length).prod
      simp only [spTau113, List.length_map, List.prod_cons]
      rw [ih]

theorem spTau113_polarity_invariant {C C' : CNF ℕ}
    (hlen : C.map List.length = C'.map List.length) :
    spTau113 (relayNetOfCNF113 C) = spTau113 (relayNetOfCNF113 C') := by
  rw [spTau113_relayNetOfCNF, spTau113_relayNetOfCNF, hlen]

theorem spTau113_taut_eq_force (n : ℕ) :
    spTau113 (relayNetOfCNF113 (tautFamily113 n)) =
      spTau113 (relayNetOfCNF113 (forceFamily113 n)) := by
  apply spTau113_polarity_invariant
  simp [tautFamily113, forceFamily113, tautClause113, forceClause113]

theorem spTau113_tautFamily (n : ℕ) :
    spTau113 (relayNetOfCNF113 (tautFamily113 n)) = 2 ^ n := by
  rw [spTau113_relayNetOfCNF]
  induction n with
  | zero => simp [tautFamily113]
  | succ n ih =>
      rw [tautFamily113_succ]
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      rw [ih]
      simp [tautClause113, pow_succ, Nat.mul_comm]

/-- EXACT COMPOSITION-SPECIFIC FAILING TERM (C2, polarity erasure / C3 & C14). -/
theorem relaySpanning_failing_term (D : RelayNet113 × ℕ → Bool)
    (hD : ∀ N q, D (N, q) = true ↔ q ≤ spTau113 N) :
    ∀ n : ℕ, 2 ≤ n →
      D (relayNetOfCNF113 (forceFamily113 n), 2) = true ∧
      ¬ (2 ≤ SharpSAT (forceFamily113 n)) ∧
      D (relayNetOfCNF113 (forceFamily113 n), 2) =
        D (relayNetOfCNF113 (tautFamily113 n), 2) := by
  intro n hn
  have htau : spTau113 (relayNetOfCNF113 (forceFamily113 n)) = 2 ^ n := by
    rw [← spTau113_taut_eq_force n, spTau113_tautFamily]
  have hpow4 : 4 ≤ 2 ^ n := by
    have hmono : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using hmono
  have hDtrue : D (relayNetOfCNF113 (forceFamily113 n), 2) = true :=
    (hD _ 2).2 (by rw [htau]; omega)
  have hiff : (D (relayNetOfCNF113 (forceFamily113 n), 2) = true) ↔
      (D (relayNetOfCNF113 (tautFamily113 n), 2) = true) := by
    rw [hD _ 2, hD _ 2, spTau113_taut_eq_force n]
  have hsame : D (relayNetOfCNF113 (forceFamily113 n), 2) =
      D (relayNetOfCNF113 (tautFamily113 n), 2) := by
    cases hF : D (relayNetOfCNF113 (forceFamily113 n), 2) <;>
    cases hT : D (relayNetOfCNF113 (tautFamily113 n), 2) <;> simp_all
  refine ⟨hDtrue, ?_, hsame⟩
  rw [sharpSAT_forceFamily113]
  norm_num

theorem relaySpanning_failing_term_orderRefutation
    (D : RelayNet113 × ℕ → Bool)
    (hD : ∀ N q, D (N, q) = true ↔ q ≤ spTau113 N) :
    ¬ ∀ C : CNF ℕ, ∀ q : ℕ,
      D (relayNetOfCNF113 C, q) = true ↔ q ≤ SharpSAT C := by
  intro hcorrect
  obtain ⟨htrue, hfalse, _⟩ := relaySpanning_failing_term D hD 2 (by norm_num)
  have hDfalse : D (relayNetOfCNF113 (forceFamily113 2), 2) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have := (hcorrect (forceFamily113 2) 2).1 ht
    omega
  rw [htrue] at hDfalse
  cases hDfalse

end CompositionC2

/-! ## C3 — Geographic information systems (geometric-network routing table)
  × Time geography (critical-path analysis on the clause precedence DAG)
  × Telecommunications engineering (store-and-forward packet routes).

  Effect cast (Fig 6 :30): network adjacency → precedence/critical path →
  store-and-forward route enumeration → circuit query topology
  (C14/C31/C40/C46). Typed bond: ROUTE-ENUMERATION / CRITICAL-PATH BOND,
  NOT `EXCHANGEABLE-CURRENCY-BOND66`. Two exact failing terms:
  (i) critical-path scalar is polarity-blind and collides;
  (ii) the multiplicity-faithful route table needs `2^n` distinct routes,
  exceeding `(n+1)^k` for any fixed degree `k` (Ω(2^n) size). -/

section CompositionC3

/-- Clause precedence DAG of time-geography critical-path analysis: each
    clause activity precedes the next along a single chain. Its longest-chain
    (critical-path) length is the number of activities `C.length`; precedence
    carries NO literal polarity. -/
def clausePrecedence113 (C : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range C.length).map (fun j => (j, j + 1))

def critPath113 (C : CNF ℕ) : ℕ := C.length

/-- Store-and-forward route table: the set of complete routing-decision
    assignments that reach the sink in the assignment DAG of C. -/
def routeTable113 (C : CNF ℕ) : Finset (C.vars.toFinset → Bool) :=
  Finset.univ.filter fun τ => C.eval (C.extendAssignment τ) = true

theorem card_routeTable113 (C : CNF ℕ) :
    (routeTable113 C).card = SharpSAT C := rfl

theorem critPath113_taut_eq_force (n : ℕ) :
    critPath113 (tautFamily113 n) = critPath113 (forceFamily113 n) := by
  simp [critPath113, tautFamily113, forceFamily113]

/-- FAILING TERM C3(i) (critical-path / OR-currency collapse): any Boolean
    test determined by `q ≤ critPath113 C` cannot decide `q ≤ SharpSAT C`. -/
theorem critPath113_failing_term (D : CNF ℕ × ℕ → Bool)
    (hD : ∀ C q, D (C, q) = true ↔ q ≤ critPath113 C) :
    ∀ n : ℕ, 2 ≤ n →
      D (forceFamily113 n, 2) = true ∧
      ¬ (2 ≤ SharpSAT (forceFamily113 n)) := by
  intro n hn
  have hcrit : critPath113 (forceFamily113 n) = n := by
    simp [critPath113, forceFamily113]
  have hDtrue : D (forceFamily113 n, 2) = true :=
    (hD _ 2).2 (by rw [hcrit]; omega)
  refine ⟨hDtrue, ?_⟩
  rw [sharpSAT_forceFamily113]
  norm_num

/-- FAILING TERM C3(ii) (Ω(2^n) route-table size): the exact
    multiplicity-faithful routing table of `tautFamily113 n` has `2^n`
    distinct routes, which exceeds `(n+1)^k` for every fixed degree `k` at
    some finite scale `n`. -/
theorem four_d_sq_add_one_lt_two_pow (d : ℕ) (hd : 1 ≤ d) :
    4 * d ^ 2 + 1 < 2 ^ (4 * d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
      have hpow : 2 ^ (4 * (d + 1) - 1) = 16 * 2 ^ (4 * d - 1) := by
        have he : 4 * (d + 1) - 1 = (4 * d - 1) + 4 := by omega
        rw [he, pow_add]
        norm_num
        ring
      rw [hpow]
      nlinarith [ih]

theorem poly_lt_two_pow_113 (k : ℕ) :
    ∃ n : ℕ, (n + 1) ^ (k + 1) < 2 ^ n := by
  let d := k + 2
  refine ⟨4 * d ^ 2, ?_⟩
  have hd : 1 ≤ d := by omega
  have hbase : 4 * d ^ 2 + 1 < 2 ^ (4 * d - 1) :=
    four_d_sq_add_one_lt_two_pow d hd
  have hlt : 4 * d ^ 2 + 1 < 2 ^ (4 * d) := by
    exact lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hkd : k + 1 ≤ d := by omega
  have hmono : (4 * d ^ 2 + 1) ^ (k + 1) ≤ (4 * d ^ 2 + 1) ^ d :=
    Nat.pow_le_pow_right (by omega) hkd
  have hstrict : (4 * d ^ 2 + 1) ^ d < (2 ^ (4 * d)) ^ d :=
    Nat.pow_lt_pow_left hlt (by omega : d ≠ 0)
  calc
    (4 * d ^ 2 + 1) ^ (k + 1) ≤ (4 * d ^ 2 + 1) ^ d := hmono
    _ < (2 ^ (4 * d)) ^ d := hstrict
    _ = 2 ^ (4 * d ^ 2) := by
      rw [← Nat.pow_mul]
      congr 1
      ring

theorem routeTable_exponential_size_failing_term (k : ℕ) :
    ∃ n : ℕ, (n + 1) ^ (k + 1) < (routeTable113 (tautFamily113 n)).card := by
  obtain ⟨n, hn⟩ := poly_lt_two_pow_113 k
  refine ⟨n, ?_⟩
  rw [card_routeTable113, sharpSAT_tautFamily113]
  exact hn

end CompositionC3

section Calibration

#print axioms closureGamma113b02
#print axioms tautFamily113_succ
#print axioms forceFamily113_succ
#print axioms mem_vars_tautFamily113
#print axioms mem_vars_forceFamily113
#print axioms varsToFinset_tautFamily113
#print axioms varsToFinset_forceFamily113
#print axioms numVars_tautFamily113
#print axioms tautClause113_eval
#print axioms tautFamily113_eval
#print axioms forceClause113_eval_iff
#print axioms forceFamily113_eval_iff
#print axioms sharpSAT_tautFamily113
#print axioms sharpSAT_forceFamily113
#print axioms succ_le_two_pow_113
#print axioms minCut113_le_cutCap113
#print axioms mem_sinkSideCut113
#print axioms cap_assignNet_src
#print axioms cap_assignNet_sink
#print axioms srcCut_valid113
#print axioms sinkSideCut_valid113
#print axioms srcCutCap113
#print axioms sinkSideCutCap113
#print axioms assignNet_minCut_le
#print axioms assignNet_minCut_failing_term
#print axioms spTau113_relayNetOfCNF
#print axioms spTau113_polarity_invariant
#print axioms spTau113_taut_eq_force
#print axioms spTau113_tautFamily
#print axioms relaySpanning_failing_term
#print axioms relaySpanning_failing_term_orderRefutation
#print axioms card_routeTable113
#print axioms critPath113_taut_eq_force
#print axioms critPath113_failing_term
#print axioms four_d_sq_add_one_lt_two_pow
#print axioms poly_lt_two_pow_113
#print axioms routeTable_exponential_size_failing_term

end Calibration

end FrontierComposition113_b02
