# Loop transfer_t4bind_01: T4 replay binding preparation (pre-bump)

DECIDES: the exact post-bump T4 binding skeleton (from
`TierAPinHypV3` pin fields + decider to the repo
`SepACC0Thr LangT memNQuasiPT memACC0ThrT` conclusion), the precise
clone conclusion shape T4 must match (extracted by direct read),
and the complete named mapping-gap list between clone conclusion
and repo conclusion, with definitional components kernel-proved
now in `lean/TransferT4BindShadow.lean`.
HOURS: one census pass (BridgeEquivShadow sections 1/13/16,
TransferDecompShadow T1/T4/T6, FrontierLockstepShadow,
FrontierPortShadow clone quotes), direct reads of the three
clone endpoints, one standalone shadow file, one serialized
kernel build.
PRIOR CASE: loop_transfer_decomp_01 (b9002120: `htransfer == T4`
exactly, `transfer_iff_hierarchyStep`), loop_transfer_decomp_02
(fcc999e6: T1/T5/T6 DISCHARGED, T2/T3/T4 REPLAY-ABLE from clone
post-lockstep), loop_frontierlockstep_02 (21f9438d: green 22 top
modules at v4.37 incl SlotIIAtom, ThrCheck EXIT=0 both endpoints
resolve; bump BLOCKED on R1 HillAssemblySpec PaperLib imports),
loop_frontierlockstep_03 (patch spec + risk register R1-R5).
SCOPE RULINGS (user 2026-12-22, REMAINING_TASKS.md S1-S4): Tier A
suffices (Tier B = named hypothesis, not required in-repo); B0
on-image suffices (S2: no global-coding subfield may appear in
this mapping, and any gap secretly assuming global B0 is flagged);
TC0 carried as `Tc0OpenHyp`; V3 optional-scope. Consequence: this
binding prep is on the P-critical path
(htierA bundle -> T4 binding -> synthesis); the pin bump remains
gated on lockstep R1 resolution (loop_04, sister session) + quiet
window.
ANALOGUE: `ThrThrLowerHyp.transfer` (Tier B) corroborates shape
only; Tier A suffices per S1, no Tier B content used here.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
unconditional separation claim. Conditional labels preserved.
P VS NP VERDICT chain item B3a/B4 interface (T4 binding).

QUESTION (effect terms): post-bump, T4 must be bound in-repo in
one loop. What is the exact theorem shape, what does the clone
actually conclude (unconditional vs conditional endpoint, modulus
side-conditions, length function), and which repo-side predicates
must be identified with which clone-side predicates — with every
mismatch named as a subfield and its difficulty class, and the
definitional ones proved now?

DOMAIN CENSUS (actors: one clone unconditional endpoint, one
clone conditional endpoint, one clone decider endpoint, one repo
pin bundle, one repo separation predicate; currencies: verbatim
statements with file:line, kernel outcomes):

- Repo: `SepACC0Thr` BridgeEquivShadow:80-82; `AccThrDeciderHyp`
  :107-113; `AccThrSepTransferHyp` :121-125; `LockstepBumpHyp`
  :4460-4463; `TierAPinHypV3` :4476-4479 (fields `bump`, `decider`);
  consumer `bridge_equiv_prog_instance_v3` :4497-4512 (conclusion
  conjunct `SepACC0Thr LangT memNQuasiPT memACC0ThrT` :4509).
- Clone (direct reads, `C:\Users\Admin\Desktop\decode\cslib-frontier-latest`,
  namespace `Cslib.Circuits.Boolean.SymAnd`):
  - `not_forall_NQuasiP_mem_ACC0Thr`,
    `CslibFrontier/Computability/Circuit/Boolean/SymAnd/ACC0/NQuasiPNotACC0Thr.lean:203-204`.
  - `not_forall_NQuasiP_mem_ACC0Thr_of_accThrSAT`, `.../ACC0/ThrLowerBounds.lean:218-220`.
  - `exists_accThrSAT_decider (m d : ℕ)`, `.../ACC0/ThrSAT.lean:761-771`.
  - `HasFastAccThrSAT (m d : ℕ) : Prop := HasFastSAT (encAccThrCircuit 1) Sigma.fst (fun c => c.2.topDepth ≤ d) (AccThrSAT m)`,
    `.../ACC0/ThrWitnessVerifier.lean:110-111`; `AccThrSAT m := {c | ∃ x : BitString c.1, c.2.eval m x 0 = true}` :102-103.
- Import graph: `lean/lakefile.toml:5-29` declares only
  `LeanReceipts`/`SlotIIAtom` libraries, mathlib `v4.36.0` +
  FormalPapers `v4.36.0`; no cslib-frontier require, no PaperLib
  rename pre-bump. Hence (following TransferDecompShadow:10-17)
  the new file imports `SlotIIAtom` + `Mathlib...Pow.Real` only
  and replays shapes; it does not import TransferDecompShadow /
  FrontierLockstepShadow / BridgeEquivShadow.

## TETHER (primary, verbatim, before verdicts)

- Fig 8 :40-42 "Underivable-in-principle and
  unreachable-at-this-budget are different facts... Unreachable-
  at-budget: the term is already in the closure and was not
  found, so the remedy is more search, not another atom."
  Use here: every T4 gap below is unreachable-at-budget (clone
  formalized upstream, replay priced by the bump), none is
  underivable; the remedy is the scheduled one-loop binding, not
  new mathematics.
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM."
  Use here: the binding shape is bound now as ordinary named
  terms (`t4Bind_uncond`, `t4Bind_cond`, `CloneSepUncond`,
  `CloneSepCond`, `DeciderToFastHyp`, `T4BindGap`), refutable by
  name at the post-bump loop if the import surface differs.
- Fig 6 :32 "An instrument is not built from a description. It
  is improved from a worse instrument already returning
  something." Use here: the skeleton is improved from the
  returning instruments (`transfer_iff_hierarchyStep`,
  predicate-transport logic), not from a description of the
  Murray-Williams proof.

Triangulation of the header: triangulated (three distinct lines,
low overlap).

## 1. CLONE CONCLUSION SHAPE (quoted, verified by direct read)

Unconditional endpoint, `NQuasiPNotACC0Thr.lean:203-204`:

```
theorem not_forall_NQuasiP_mem_ACC0Thr :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr
```

It is the `κ = 1` polynomial-size case of
`not_forall_NQuasiP_quasiPoly_ACC0Thr (κ : ℕ)` (:177-181), whose
proof (:185-187) feeds the assumed containment's modulus `m`
into `exists_accThrSAT_decider m (d + 3)`. The modulus component
of `mem_ACC0Thr_iff` is discarded there (`⟨m, -, hLm⟩`, :207).

Conditional endpoint, `ThrLowerBounds.lean:218-220`:

```
theorem not_forall_NQuasiP_mem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr
```

Here the proof consumes `mem_ACC0Thr_iff.1` as
`⟨m, hm, d, s, hs, h⟩` (:223) and applies `hSAT m hm (d + 3)`
(:192 in the κ-form): `hm : m ≥ 2` is the `2 ≤ m` component of
`mem_ACC0Thr_iff`, matching the premise restriction exactly.
`HasFastAccThrSAT m d` unfolds (ThrWitnessVerifier:110-111) to
`HasFastSAT (encAccThrCircuit 1) Sigma.fst (fun c => c.2.topDepth ≤ d) (AccThrSAT m)`
with `AccThrSAT m = {c | ∃ x : BitString c.1, c.2.eval m x 0 = true}`
(:102-103): note `Sigma.fst` is the length function.

Decider endpoint, `ThrSAT.lean:761-771`: for every `m d`, constants
`0 < ε < δ < 1`, `0 < c₀`, decider on `Σ n, AccThrCircuit n 1`
with `ComputableInOWithOutput` field; correctness/runtime under
guards `c.2.topDepth ≤ d`, `(encAccThrCircuit 1 c).length ≤ 2^(c.1^ε)`;
runtime `(T c : ℝ) ≤ M * 2^(c.1 - c₀ * c.1^δ) + M`.

Component mapping to repo predicates:

| clone component | repo-side name | status |
|---|---|---|
| `L : Language Bool` | `LangT` := `Language Bool` at instantiation | G1 engineering (`rfl` once named) |
| `(L : Set (List Bool)) ∈ NQuasiP encBits` | `memNQuasiPT L` (BridgeEquivShadow:724, 4499) | G2 engineering (lambda-defeq; `predIff_rfl`) |
| `L ∈ ACC0Thr` | `memACC0ThrT L` (BridgeEquivShadow:725, 4499) | G2′ engineering (lambda-defeq) |
| `c.1` / `Sigma.fst` length | `inputLenT c` (BridgeEquivShadow:724, 4498) | G3 definitional (`accThrDecider_transport_inputLen`, `rfl` at `fun c => c.1`) |
| `∃ x : BitString c.1, c.2.eval m x 0 = true` + guards | `evalSatT c` (guarded predicate) | G4 engineering replay (T1/T6 abstractly DISCHARGED, TransferDecompShadow:131-143, 387-412; clone instantiation pending) |
| `∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d` | `DeciderToFastHyp.of_decider` conclusion (named here) | G5 formalization (T2/T3 replay; carries `ComputableInOWithOutput`, not present in repo `AccThrDeciderHyp`) |
| modulus `m ≥ 2` (`hm` of `mem_ACC0Thr_iff`) | restriction of the `∀ m` decider to `m ≥ 2` | G7 engineering (weakening; both quoted proofs visible above) |

## 2. BINDING SKELETON (kernel-proved conditionally)

In `lean/TransferT4BindShadow.lean` (namespace
`TransferT4BindShadow`), replaying BridgeEquivShadow:80-82,
107-113, 121-125, 4460-4463, 4476-4479 and
TransferDecompShadow:154-158:

- `sepACC0Thr_unfold`, `cloneSepUncond_iff_sep` (`Iff.rfl`):
  the repo and clone conclusions are the same negated universal
  under identical predicates — definitional, discharged.
- `sep_of_cloneSep_of_predIff` / `cloneSep_of_sep_of_predIff`:
  pointwise predicate iffs transport the conclusion both ways.
  DISCHARGED logic; no coding/retraction/surjectivity hypothesis
  occurs (S2 satisfied with room to spare: the iff's are on the
  language type itself).
- `predIff_rfl`: at lambda instantiation the iffs are `Iff.rfl`.
- `accThrDecider_transport_inputLen`: pointwise-equal length
  functions transport `AccThrDeciderHyp`; at
  `inputLenT := fun c => c.1` / clone `Sigma.fst` the hypothesis
  is `∀ c, c.1 = c.1`. DISCHARGED.
- `hierarchyStep_of_cloneUncond`: T4 (`HierarchyStepHyp`) from
  the unconditional endpoint; decider premise vacuous (honest
  label in-file: the clone proof consumed the decider internally
  at NQuasiPNotACC0Thr:185-187).
- `hierarchyStep_of_cloneCond`: T4 from the conditional endpoint
  via named `DeciderToFastHyp`; decider consumed at the T4 step.
- **Main skeletons** (the exact post-bump theorem shapes):
  - `t4Bind_uncond`: `TierAPinHypV3 CircT inputLenT evalSatT
    slotOk thrOk fpOk` (fields `bump.slot437`,
    `bump.thrImportable437`, `bump.formalPapers437`, `decider`)
    + pointwise predicate iffs + `CloneSepUncond` ⇒
    `SepACC0Thr LangT memNQuasiPT memACC0ThrT`.
  - `t4Bind_cond`: same pin bundle + `DeciderToFastHyp` +
    `CloneSepCond` + predicate iffs ⇒ same conclusion, via T4.
  - `hierarchyStep_of_t4Bind_cond`: the T4-grade recovery.
  - `bump_of_tierAPinV3`: pin-field projection.
  Post-bump each hypothesis is discharged by import
  (`not_forall_NQuasiP_mem_ACC0Thr` / `..._of_accThrSAT`,
  `exists_accThrSAT_decider` through G4/G5) and the theorems
  reduce to applications: one loop, no new proofs expected
  beyond G5's conversion packaging if the unconditional route is
  not taken.

Route decision recorded: prefer `t4Bind_uncond` post-bump — it
replays the endpoint ThrCheck already resolved at v4.37
(lockstep_02) and needs G1-G4 only; `t4Bind_cond` is banked for
the case the unconditional endpoint's import cone is the blocked
one (its closure was the larger 1503-module one per
BridgeEquivShadow:3897-3899, vs ThrSAT-only scratch scope).

## 3. GAP LIST (named subfields, difficulty, B0 audit)

| gap | mismatch | class | closure |
|---|---|---|---|
| G1 `gLangCast` | `LangT` vs `Language Bool`; `(L : Set (List Bool))` cast | engineering | instantiation `rfl` |
| G2 `gPredNQP`/`gPredACC` | `memNQuasiPT`/`memACC0ThrT` vs `∈ NQuasiP encBits` / `∈ ACC0Thr` | engineering | lambda-defeq (`predIff_rfl`) |
| G3 `gInputLen` | `inputLenT` vs `c.1` = `Sigma.fst` | engineering (definitional) | `accThrDecider_transport_inputLen` + `rfl` |
| G4 `gEvalSatGuard` | `evalSatT` vs guarded `∃ x, eval m x 0` (`BitString c.1`, `topDepth ≤ d`, encLen guard) | engineering (replay) | abstract discharge banked (T1/T6); instantiation only |
| G5 `gDeciderToFast` | repo decider vs `∀ m ≥ 2 ∀ d, HasFastAccThrSAT m d` incl. `ComputableInOWithOutput` field absent repo-side | formalization | T2/T3 replay from clone (only needed on conditional route) |
| G7 `gModulus` | `∀ m` (decider) vs `∀ m ≥ 2` (conditional premise); `hm : 2 ≤ m` from `mem_ACC0Thr_iff` | engineering | weakening; visible in both quoted proofs |

B0 audit (S2): **no gap secretly assumes global B0.** G1-G7 are
predicate/length/eval identifications on fixed types; none
quantifies over codings, none needs surjectivity of any
`encode`, and the transport theorems of §2 carry no
retraction hypothesis at all. A global-coding gap would appear
only if a future strengthening required the repo predicates to
range over an image/co-image of some coding — that demand is not
in the banked fields (same argument shape as decomp_01 §4 for
V3). Flag recorded: if the post-bump instantiation finds
`memNQuasiPT` must be transported along a coding `LangT → Language Bool`
that is not the identity, that is a *new* named gap (on-image,
per S2), not a global one.

Weighted remainder on the replay route: G1+G2+G3+G7 engineering
(instantiation, est. <1 loop combined) + G4 engineering replay +
G5 formalization only if the conditional route is forced.
Unconditional route total: 1 loop (import + instantiate + apply
`t4Bind_uncond`), matching the lockstep_02 ThrCheck evidence
that both endpoints already resolve in the merged graph.

## 4. DOPPLER FIELDS

- N_before: T4 as one REPLAY-ABLE unbundled term (decomp_02
  weighted remainder contribution: T4 replay = 3 of the 10).
- N_after (this loop's census): 7 named gaps G1-G5+G7 (G2 counted
  as the predicate pair), of which definitional/logic parts
  DISCHARGED in-file (unfolding, transport both ways,
  inputLen transport, both T4 routes as conditional glue, both
  binding skeletons): closed-in-file 5 theorem groups; open at
  instantiation: G4-clone-instantiation, G5 (conditional route
  only), G7 packaging. Net shift: T4's post-bump work itemized
  from 1 replay term to 3 residual instantiation tasks
  (unconditional route) with all shapes kernel-checked today.
- Depth: implication-field stratum to endpoint-instantiation
  stratum.
- error_named: yes. Binding failing term post-bump: G5 if the
  unconditional endpoint's cone is blocked (else G4
  instantiation). ETA: 1 loop post-bump (unconditional route);
  conditional route adds G5 packaging within the same loop
  budget per lockstep_01 pricing.
- Persistence/classification clocks: unchanged (no A1-A3 term
  touched); P VS NP VERDICT chain T4 only.

## 5. KERNEL

`lake env lean TransferT4BindShadow.lean` from `lean/`, via the
build-slot wrapper (`-Owner transfer-t4bind`): EXIT=0 (re-run
after the `_htierA` rename below; sole warning on first run was
the unused-variable linter at the unrenamed binder).
`#print axioms` for all 15 theorems in-file: no axioms for
`sepACC0Thr_unfold`, `cloneSepUncond_iff_sep`,
`sep_of_cloneSep_of_predIff`, `cloneSep_of_sep_of_predIff`,
`predIff_rfl`, `classifyGap_deciderToFast`,
`classifyGap_inputLen`, `no_global_coding_gap`; standard trio
[propext, Classical.choice, Quot.sound] for
`accThrDecider_transport_inputLen`, `hierarchyStep_of_cloneUncond`,
`hierarchyStep_of_cloneCond`, `bump_of_tierAPinV3`, `t4Bind_uncond`,
`t4Bind_cond`, `hierarchyStep_of_t4Bind_cond`; 0 sorryAx.
Note on `t4Bind_uncond`: the proof term is predicate transport
alone, so the pin bundle parameter is carried unused
(`_htierA`); the docstring in-file states this exactly rather
than claiming decider consumption on the unconditional route.

## 6. REFINED FRONTIER (post-bump, in order)

1. Land lockstep bump (R1 resolved + quiet window; sister
   loop_04 record governs).
2. Instantiate `LangT := Language Bool`,
   `memNQuasiPT`/`memACC0ThrT` at lambda form, `inputLenT := fun c => c.1`
   (G1-G3, `rfl`), discharge predicate iffs by `predIff_rfl`.
3. Import `not_forall_NQuasiP_mem_ACC0Thr`; apply `t4Bind_uncond`.
   Fallback: `exists_accThrSAT_decider` → G4/G5 → `t4Bind_cond`.
4. Feed the resulting `SepACC0Thr` conjunct to synthesis
   (htierA bundle → T4 binding → synthesis, per S1-S4 path).

No P=NP or P!=NP claim, no lower-bound claim, no unconditional
separation claim. Sister files read only; clone read only.
