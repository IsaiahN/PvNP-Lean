# Loop transfer_t4bind_03: T4 binding EXECUTION at bumped pins

DECIDES: the post-bump instantiation of the loop_01/02 skeleton
— clone endpoint imported in-repo, pin bundle inhabited,
final theorem `t4SepACC0Thr_postBump` with no
`PostBumpFields` hypotheses remaining.
HOURS: name-resolution probes (2 scratch builds, deleted), one
targeted clone-module build (9700 jobs), one append (§9) to
`lean/TransferT4BindShadow.lean`, one serialized kernel build.
PRIOR CASE: loop_transfer_t4bind_01 (02eaee3d), _02 (9999edeb);
bump commit 25de0394 (v4.37.0: toolchain leanprover/lean4:v4.37.0,
mathlib b19a33db, PaperLib 7f255308, cslib-frontier 4e305867 →
cslib 563b555c) + lockstep_06 record 8874dd45.
ANALOGUE: none needed.
LIMIT: no P=NP claim, no P!=NP claim, no lower-bound claim
beyond the SepACC0Thr conjunct form at the clone instantiation
(Tier A conditional label preserved: the separation content is
the clone's theorem, imported, not reproved or claimed as
ours). P VS NP VERDICT chain T4: EXECUTED.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It
  is improved from a worse instrument already returning
  something." Use here: §§1-8 conditional skeleton improved by
  import, not rebuilt.
- Fig 8 :40-42 unreachable-at-budget vs underivable. Use here:
  every residual was unreachable-at-budget (clone formalized
  upstream); this loop spends the budget (targeted 9700-job
  build) rather than importing a new atom.
- Fig 5 :65-66 ordinary term: the final binding is bound as
  `t4SepACC0Thr_postBump`, refutable by name.

Triangulation: triangulated (three distinct lines, low overlap).

## 1. IMPORT (resolved name, quoted)

Module: `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`
(library `CslibFrontier`, require `cslib-frontier` rev 4e305867
at lean/lakefile.toml:35-38). The module's olean was absent in
this checkout post-bump; built targeted first:
`lake build CslibFrontier...NQuasiPNotACC0Thr` via wrapper,
9700 jobs, EXIT=0.

`#check` in the §9 build log (verbatim resolutions):

```
Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr :
  ¬∀ L ∈ Cslib.Complexity.NQuasiP Cslib.Encoding.encBits,
    L ∈ Cslib.Circuits.Boolean.ACC0Thr
Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider : ∀ (m d : ℕ), ...
```

Types: `Cslib.Circuits.Boolean.AccThrCircuit : ℕ → ℕ → Type`,
`Cslib.Circuits.Boolean.encAccThrCircuit (m_out) :
(Σ n, AccThrCircuit n m_out) ↪ List Bool`,
`Cslib.Encoding.encBits : List Bool ↪ List Bool`,
`Cslib.Circuits.Boolean.ACC0Thr : Set (Language Bool)` (root
`Language`), `Cslib.BitString`, `AccThrCircuit.eval :
C → ℕ → (Fin n → Bool) → Fin m_out → Bool`,
`AccThrCircuit.topDepth : C → ℕ`.

## 2. PER-FIELD INHABITATION

- **slot437** (SlotIIAtom at v4.37): INHABITED. Evidence: this
  file imports SlotIIAtom and elaborates EXIT=0 in the same
  build; bump critical set rebuilt SlotIIAtom EXIT=0
  (25de0394/8874dd45). In `tierAPinHypV3_postBump` the outcome
  Prop is instantiated at `True` with proof `trivial` — stated
  in-file (§9 docstring) that the propositional content lives
  in the bump record, not disguised as proof content.
- **thrImportable437**: INHABITED identically; endpoint
  `#check`s and the module build above are the evidence.
- **formalPapers437**: INHABITED identically; PaperLib require
  `rev = "v4.37.0"` at lakefile.toml:28-30 (7f255308 per
  manifest, bump record).
- **decider**: INHABITED from the clone, with one honest
  typing correction to the loop_01/02 expectation. The clone
  guard `encLen ≤ 2^(n^ε)` mentions the ε chosen *inside* the
  existential (ThrSAT:762-771), so the fixed-guard shape of §7
  does not literally fit. §9 adds the dependent-guard variant
  `GuardedDeciderShapeDep` + `accThrDecider_of_guardedDep`
  (junk extension re-proved, ε named in conclusion) and
  `guardedShape9_of_clone (m d)` (drop only the
  `ComputableInOWithOutput` field ThrSAT:765, which the repo
  shape does not carry) → `decider9_of_clone (m d)`.
  **Residual, verbatim:** the inhabited decider is at
  `evalSatT = fun c => cloneGuard9 ε₀ d c ∧ evalRaw9 m c`
  where `ε₀` is the witness from
  `exists_accThrSAT_decider m d` (existentially quantified in
  `decider9_of_clone` / `tierAPinHypV3_postBump`; at `m=1, d=0`
  for the bundle). This is a definitional choice of witness,
  not a gap: consumers that need a *fixed* ε-free predicate
  must carry this ε₀ — named here so no fake `rfl` is claimed.
- `tierAPinHypV3_postBump :
  ∃ ε, Nonempty (TierAPinHypV3 CircT9 Sigma.fst
    (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) True True True)`.

## 3. FINAL THEOREM (no hypotheses remaining)

```
theorem t4SepACC0Thr_postBump :
    SepACC0Thr (Language Bool)
      (fun L => (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr)
```

Proof: `sep_of_cloneSep_of_predIff (fun _ => Iff.rfl) (fun _ =>
Iff.rfl) cloneSepUncond9`, where `cloneSepUncond9` is the
imported `not_forall_NQuasiP_mem_ACC0Thr` at the abstract
predicates (defeq, kernel-checked). G1 = identity cast
(`surjective_id'` banked loop_02, here `Iff.rfl` at lambda
form), G2 = lambda predicates, G3 = `Sigma.fst` (decider side,
banked), G7 = not needed (direct route). Axioms: standard
trio (inherited from clone cone + junk extension); 0 sorryAx.

This is the `SepACC0Thr` conjunct form consumed at
BridgeEquivShadow:4509 at the clone instantiation
(`LangT := Language Bool`, predicates at lambda form). No
claim beyond that form.

## 4. DOPPLER FIELDS

- N_before (loop_02 close): binding terms = pin interior +
  clone endpoint (2 non-definitional fields).
- N_after: 0 binding fields remaining in
  `t4SepACC0Thr_postBump`; decider-side residual = the named
  `ε₀`-guarded predicate choice (witness-carrying, not open
  work). Closed this loop: import, 3 pin outcomes, decider via
  dependent-guard variant, final instantiation.
- Depth: field-inhabitation stratum → executed theorem.
- error_named: yes. Binding failing term: none in T4 scope;
  upstream residual (not T4): `TierAPinHypV3` consumers must
  accept the ε₀-guarded `evalSatT`, and whole-repo deferred
  files remain UNMEASURED-DEFERRED-POSTVERDICT per lockstep_06.
- ETA: T4 binding loop count reached 0 remaining (3 loops:
  prep, pre-bump discharges, execution).

## 5. KERNEL

Targeted clone build: `lake build …NQuasiPNotACC0Thr` EXIT=0
(9700 jobs). File build: `lake env lean TransferT4BindShadow.lean`
via wrapper EXIT=0, first attempt after name probes. Axiom
prints all §9 theorems: standard trio
[propext, Classical.choice, Quot.sound] (clone cone inherited);
0 sorryAx; no `sorry`/`admit`/`native_decide` in file (grep
clean). Scratch probe file deleted, not committed. Deprecated
`if_pos`/`if_neg` warnings in replayed guarded proofs match
banked sister form (warnings only).

## 6. REFINED FRONTIER

1. Synthesis: consume `t4SepACC0Thr_postBump` /
   `tierAPinHypV3_postBump` (ε₀-guarded predicate form named).
2. T7-sim/agree (sibling chain; banked loops govern).
3. Deferred whole-repo measurement (lockstep_06 scope).

No P=NP or P!=NP claim, no unconditional separation claim
beyond the imported clone endpoint's statement. Sister/clone
files read only (clone imported, not edited).
