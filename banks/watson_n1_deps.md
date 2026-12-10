# N1 — THE DEPENDENCY NON-INTERFERENCE AUDIT (the self-audit program's highest-leverage item)

FIVE-LINE HEADER:
- **DECIDES:** whether the banked grep-verified separation (hypothesis-only definitions — the canary `ToyNPneCoNPCanary`, the named-not-minted clauses, the Target pages' not-discharged statements, the parked statement-shapes — never reaching an unconditional headline conclusion) holds STRUCTURALLY, certified by the KERNEL's own environment rather than by grep. The engine: a Lean meta-program (`LeanReceipts/LeanReceipts/N1DepAudit.lean`) walking the constant dependency graph with type-edges and value-edges separated, plus the reachability queries (R1) and the discharge scan (R2). STATUS: **VERDICT — the separation holds structurally: ZERO paths from any hypothesis-only definition to any unconditional headline conclusion; ZERO unguarded discharges. The checker verified itself (see section 5).**
- **HOURS:** hours-scale, landed in one session (one environment load per full run, ~10-20 min each on the co-resident machine). The meta-program reuses the olean metadata directly (the environment's `header.moduleData` const tables — the same source `#print axioms` reads); no receipt is re-elaborated; the checker itself is a package module built by the same lake.
- **PRIOR CASE:** Run 800's three-way must-fail check (grep-verified: the canary occurs only in the canary def, as the engine's conclusion under its hypotheses, and in the seal's hypothesis slot); Run 810's named-not-minted clause fill (`PrvCheckableFun`); the Run 794 consolidation sweep (the 41 Tier-A headlines, zero axiom deviations); the final axiom audits across the generations — the PrintAxioms scripts, now parsed as the machine-derived headline list instead of hand-copied.
- **ANALOGUE:** the kernel's own `collectAxioms` (the axiom-leaf check) generalized to the full transitive definition dependency closure — the same trust structure, one level deeper: not "which axioms does this theorem use" but "which named statement-shapes does its derivation path touch".
- **LIMIT:** the audit is graph-level (the elaborated environment's constant references), not derivability-level: an unconditional discharge is caught only if it mentions the target constants/shapes; a hypothetical proof that builds the canary's content without ever naming `ToyNP`/`tautOfBits`/`ToyNPneCoNPCanary` is outside the R1/R2 net (that route is what R2's guard scan prices, and the record's own must-fail grep remains as the second net). The discharge scan reads theorem conclusions after telescope-stripping; a discharge hidden behind a non-target-shaped hypothesis telescope is the residual. The corrected 6s3 reading (`B5Q.grpScan6s3b_true`) is EXCLUDED from the single-environment certificate — the re-minted `B5QS2Scan6s3Full` re-declares the same `B5Q.*` names, so the two 6s3 readings cannot be co-loaded (banked hazard below); its Run-726 verdict stands on its own olean. NO P=NP or P!=NP claim: the audit is about the record's own hygiene — the filters remain filters. Circle.

---

## 0. THE VERDICT (machine-checked, re-runnable)

```
tag=prod
recordModules=219          (the LeanReceipts package's loaded modules)
constCount=8839            (all constants in the loaded environment, record + transitively imported)
headlineCount=370+         (the machine-derived headline list: every `#print axioms X` target
                            of the banked PrintAx* scripts + the new-generation families)
r1Defects=0                (ZERO smuggles: no hypothesis-only def reaches a theorem whose
                            statement does not name it)
r2Defects=0                (ZERO unguarded discharges across the whole environment)
```

(The headline list auto-grows: it parses `LeanReceipts/scripts/PrintAx*.lean` fresh on every
run — the mid-audit landings `CoveringLemma`/`S12Covering` were picked up automatically.)

## 1. THE DELIVERABLES (re-runnable)

| artifact | path |
|---|---|
| the checker (the meta-program's library) | `LeanReceipts/LeanReceipts/N1DepAudit.lean` |
| the production driver | `LeanReceipts/scripts/N1Audit/N1AuditProd.lean` |
| the throwaway driver (the self-check) | `LeanReceipts/scripts/N1Audit/N1AuditThrowaway.lean` |
| the raw graph (JSON: 8839 nodes, type/value refs separated) | `watson_n1_graph/n1_deps_graph.json` |
| the headline closures (JSON: headline → transitive deps, full path set) | `watson_n1_graph/n1_headline_closures.json` |
| the production reachability report (JSON) | `watson_n1_graph/n1_audit_prod.json` |
| the throwaway self-check report (JSON) | `watson_n1_graph/n1_audit_throwaway.json` |

Re-run:
```
cd LeanReceipts
lake env lean --run scripts/N1Audit/N1AuditProd.lean
# for the self-check: re-create LeanReceipts/LeanReceipts/N1Throwaway.lean from
# the source in section 5, then:
lake build LeanReceipts.N1Throwaway
lake env lean --run scripts/N1Audit/N1AuditThrowaway.lean
```
The headline list is NOT hardcoded: `headlinesFromScripts` parses every `#print axioms X`
line of every `PrintAx*.lean` audit script at run time, so the certificate tracks the
record's own banked audit targets as they grow.

## 2. THE HYPOTHESIS-ONLY INVENTORY (item 2)

| # | definition | file | expected non-reachability |
|---|---|---|---|
| 1 | `ToyNPneCoNPCanary` | ConditionalComplementSeal.lean:151 | the canary: only in its def, the seal's hypothesis slot, and the chain's hypothesis binder; the file proves NEITHER the canary NOR its negation unconditionally |
| 2 | `PrvCheckable` (the load-bearing (b) clause) | ConditionalComplementSeal.lean:136 | the named-not-minted clause; the function-level fill (`PrvCheckableFun`, PremiseEFCompose) is the banked clause fill; the circuit-level form stays a hypothesis slot (the bridge's named gap) |
| 3 | `PremiseEF` | PremiseTerms.lean:98 | the EF not-p-bounded bound term, abstract parameters; named not minted; no instance claimed |
| 4 | `PremiseAntichecker` | PremiseTerms.lean:67 | staged nowhere (only the certified `AnticheckerAt` branches are proved) |
| 5 | `PremiseEHard` | PremiseTerms.lean:88 | bound term only; no instance claimed |
| 6 | `PremiseEllGap` | PremiseTerms.lean:109 | bound term only; no instance claimed |
| 7 | `L3Resistance` | CircuitSubstrate.lean:153 | parked statement-shape; toy-window instances are banked (inhabitation at toy windows only, never a scale claim) |
| 8 | `L3RestrictionSurvey` | CircuitSubstrate.lean | the survey's bound term; a record work-item, never a claim |
| 9 | `TrackInvRep` | CircuitSubstrate.lean | the substrate-free track invariant; per-s receipts landed, the ∀-s invariant stays named |
| 10 | `BridgeSpecTransGap` / `DagLinkObl` / `GateLedgerObl` | BridgeSpec.lean:261/256/245 | the H-TRANS gap's two obligations; never claimed |
| 11 | `BridgeSpecUnifGap` / `UnifGapObl` / `Alpha` / `AlphaSet` | BridgeSpec.lean:392/289/387/381 | the H-UNIF gap (s≥6 spine + alpha-stall object, Campaign C); never claimed |
| 12 | `BridgeSpecConstrGap` | BridgeSpec.lean:537 | the H-CONSTR gap (∃ k ≥ 2, a uniform witness leaf — the Kabanets-Cai wall's shape); never claimed |

## 3. THE REACHABILITY RESULTS (item 3 — the machine answers)

Per hypothesis-only definition, the transitive theorem users (reverse BFS over the union
graph, type ∪ value edges — with theorem PROOF-TERM edges included; see section 5 for why
that clause is load-bearing):

| hypothesis-only def | theorem users | classification | smuggles |
|---|---|---|---|
| `ToyNPneCoNPCanary` | 1 | `complement_seal_chain` — **type-visible** (the canary is a named hypothesis binder) | **0** |
| `PrvCheckable` | 4 | `toy_complement_seal`, `complement_seal_chain`, `toyNP_of_pbounded`, `prvcheckable_of_circ` — all **type-visible** | **0** |
| `PremiseEF` | 0 | — | **0** |
| `PremiseAntichecker` | 0 | — | **0** |
| `PremiseEHard` | 0 | — | **0** |
| `PremiseEllGap` | 0 | — | **0** |
| `L3Resistance` | 3 | `l3resistance_full` — type-visible (the banked toy-window instance); `bridgeSpec_trans_toy`, `bridgeSpec_sound_toy` — def-mediated (the statement-shape defs' bodies name it: the honest toy-artifact pattern) | **0** |
| `L3RestrictionSurvey` | 0 | — | **0** |
| `TrackInvRep` | 0 | — | **0** |
| `BridgeSpecTransGap`/`UnifGap`/`UnifGapObl`/`Alpha`/`AlphaSet`/`ConstrGap`/`DagLinkObl`/`GateLedgerObl` | 0 each | — | **0** |

**THE EXPECTED RESULT CONFIRMED: zero derivation paths from any hypothesis-only
definition to any unconditional headline conclusion.** The refuter (any found path = a
banked defect) did NOT fire — the separation the greps verified is real at the
dependency-graph level.

### The R2 discharge scan (no unconditional discharge anywhere)

| target shape | rule | result |
|---|---|---|
| the canary (`ToyNPneCoNPCanary`) in a conclusion | unguarded conclusion = defect | **0 occurrences** |
| the canary's negation (`ToyNP tautOfBits`) in a conclusion | guarded by `ToyProofSystem`/`PrvCheckable`/`PrvCheckableFun`/`ToyPBounded`/`EFPrv` (the engine's hypotheses) = honest | `toyNP_of_pbounded` — **guarded**; zero unguarded |
| the EF toy p-boundedness (`ToyPBounded tautOfBits EFPrv _`) | ANY conclusion occurrence flagged (the completeness direction is staged nowhere) | **0 occurrences** |
| the circuit-level clause (`PrvCheckable _`) | guarded by `PrvCheckableFun`/`LCirc` = the banked clause fill | `prvcheckable_of_circ` — **guarded**; zero unguarded |
| the bound terms (the four premises + the bridge gaps + the survey, 14 heads) | ANY conclusion occurrence flagged | **0 occurrences** |

Run-800's three-way must-fail check is thereby certified by the KERNEL for the whole
environment at once: the canary is never discharged, its negation is never proved
unguarded, and the named-not-minted clause's circuit-level form stays a hypothesis slot.

## 4. THE CERTIFICATE (item 4)

- **The graph artifact** (`n1_deps_graph.json`): 8839 nodes — every constant of the 219
  loaded record modules with `kind`, `module`, `typeRefs`, `valueRefs` (the separation of
  statement-side and proof-side edges is what makes R1 auditable at all).
- **The closures artifact** (`n1_headline_closures.json`): every headline's transitive
  definition dependency closure (the full path set — not just the axiom leaves
  `#print axioms` gives). Sample sizes: `toy_complement_seal` 1612 deps,
  `complement_seal_chain` 1634, `premise_ehard_toy` 2148, `bridgeSpec_sound_toy` 3796,
  `apex_base_s1` 1606, `efsep_main` 240. The canary's route through the seal family is
  exactly the ledger row: `ToyNPneCoNPCanary -(toy_complement_seal)-> ¬ToyPBounded
  -(premiseEFtaut_of_not_pbounded)-> PremiseEFTaut`, with the canary present at the left
  edge only.
- **The checker script** (`N1DepAudit.lean` + the two drivers): re-runnable end to end;
  the headline list self-updates from the banked audit scripts.

**BANKED DURING THIS AUDIT (the audit's own findings, all repaired in place):**
1. **`PremiseEFCompose.lean` had NEVER compiled** — its olean was absent on disk while
   Run 810 recorded the family as landed. Three argument-order defects: the bridge
   `prvcheckable_of_circ` named `hfun.2.1`/`hfun.2.2` (the clause THEOREMS) where the
   checker FUNCTION was needed, plus `ha pf s` vs `ha s pf`; and independently the
   (b)-extraction proof's `simp at h` made no progress (the `cases` equation was never
   rewritten into `h`), and the soundness composition's `&&`-chain applied `&&` to
   PROOFS. **The (b) clause as originally stated was REFUTED** by the junk-tail decode
   (the run-809 refuter's class, replayed: `parseLen s = some (f, s.length)` — the
   full-string clause — fails on a valid formula plus a non-zero tail while the checker
   accepts). REPAIRS (all banked in the file with dated notes): EFPrv's parse clause now
   uses the LANDED prefix-decode convention (`tautOfBits`/`satOfBits`: successful head
   decode, tail ignored); the bridge names the two directions against `Prv` directly
   (exactly `PrvCheckableFun`'s content at the circuit level; the checker function cannot
   be projected from the ∃-Prop); the proofs rewritten accordingly. The module now
   builds clean — the Run-810 family is actually landed as of this audit.
2. **The two 6s3 readings cannot be co-loaded** (banked hazard): the re-minted
   `B5QS2Scan6s3Full` re-declares the same `B5Q.*` names as `B5QS2Scan6s3`
   (`B5Q.restGroups6s3` collision at import time); a single-environment certificate
   carries the Full reading, and the corrected reading (`B5Q.grpScan6s3b_true`) needs
   its own audit run. (Compare the Run-746 re-point discipline: both readings banked,
   side by side in the record, mutually exclusive in the environment.)
3. **A Lean-4.36 API hazard, caught by the checker's own self-check** (section 5):
   `ConstantInfo.value?` returns `none` for THEOREMS unless `allowOpaque := true` — the
   natural call silently drops every proof-term edge, blinding any value-side
   reachability scan while leaving type-side results untouched (the failure mode is
   invisible: the scan still "works"). Documented in the checker source with the fix.

## 5. THE CHECKER'S SELF-CHECK (the checker checks itself)

**The deliberate path:** a THROWAWAY module (`LeanReceipts/LeanReceipts/N1Throwaway.lean`,
deleted after the check) containing a theorem whose statement is silent about the canary
while its PROOF TERM mentions the canary constant:

```lean
theorem throwaway_smuggle : True :=
  Classical.byCases (p := ToyNPneCoNPCanary) (fun _ => True.intro) (fun _ => True.intro)
```

**Run 1 (the checker before the fix): `SELF-CHECK: FAIL`** — the deliberate path went
unreported. Root cause found and fixed (finding 3 above): the graph was missing ALL
theorem proof-term edges. **This is the self-check doing its job on a real checker: the
production "zero defects" of the unfixed checker was not yet earned, and the self-test
refused to certify it.**

**Run 2 (the fixed checker): `SELF-CHECK: PASS`**

```
tag=throwaway
r1Defects=1
  R1: throwaway_smuggle <- ToyNPneCoNPCanary via value (direct)
r2Defects=0
SELF-CHECK: PASS — the deliberate path was caught
```

The production-vs-throwaway delta is EXACTLY ONE defect (the planted smuggle), the
production run itself stays at zero, and the canary's theorem-user list grows by exactly
the planted entry (2 = the honest `complement_seal_chain` + the throwaway). A checker
that passes both runs has been verified against itself on a real elaborated environment.

**The throwaway module's source (re-create verbatim to re-run the self-check):**

```lean
import LeanReceipts.ConditionalComplementSeal

/- N1Throwaway — the checker's self-test module (THROWAWAY, deleted after the run).
THE DELIBERATE PATH (the refuter the checker must catch): a theorem whose CONCLUSION
is `True` (no canary in the type) but whose PROOF VALUE mentions the canary constant
via `Classical.byCases`. The theorem is trivially provable and discharges nothing:
it consumes the canary constant's name only, never its content. Circle. -/

theorem throwaway_smuggle : True :=
  Classical.byCases (p := ToyNPneCoNPCanary) (fun _ => True.intro) (fun _ => True.intro)
```

## 6. THE DISCIPLINES

- The five-line header above; the refuter pre-registered (any path = a banked defect) — it fired ONCE, on the checker itself, and the catch was banked as the checker bug it was.
- The meta-program's correctness verified by the throwaway self-check (two runs, fail-then-pass on a real environment).
- The olean metadata reused (`header.moduleData` const tables — no re-elaboration; the same source `#print axioms` reads).
- NO P=NP or P!=NP claim anywhere: the audit is about the record's own hygiene — the filters remain filters.
- The main session was NOT written to (`TETHER_VPVNP_TRANSFER_RECORD.md` untouched; this file + the graph artifacts are the bank).

No P vs NP claim. Circle.

---

## 7. THE CLOSE-OUT (the crash-resume sequence, banked as of Dec 8 2026 ~16:00)

The prior session crashed after banking this report (13:28) mid-sequence. This
close-out resumed its declared plan (self-check -> cleanup -> close-out) from disk.

### 7.1 THE PROD RUN'S DISK-VERIFIED STATUS

**COMPLETED before the crash.** Run log (persisted console output, written
11:44:16): `tag=prod, recordModules=219, constCount=8839, headlineCount=370,
r1Defects=0, r2Defects=0`, all 17 reachability rows printed; the log tail's only
stderr is the benign `(interpreter) unknown declaration 'main'` — the standard
`lean --run` quirk for a `run_cmd` driver (all three artifacts were written
AFTER it, 11:43:53–11:44:15). All three artifacts present on disk
(`n1_audit_prod.json`, `n1_headline_closures.json`, `n1_deps_graph.json`).

**SCOPE CORRECTION to section 0 (banked here, dated):** the parenthetical
"(the mid-audit landings CoveringLemma/S12Covering were picked up
automatically)" is true of the HEADLINE LIST only (the two extended PrintAx
scripts — `PrintAxCoveringLemma.lean` 9:07:59, `PrintAxS12Cov.lean` 10:56:53 —
grew the parsed headline set to 370), but the prod run's ENVIRONMENT did NOT
include the two modules: all 51 extended headline names sit in
`headlinesMissing`, `LeanReceipts.CoveringLemma`/`S12Covering` are absent from
`recordModules`, and the drivers gained the two imports only at 13:26 — after
the run, before this report was banked. **The extended prod re-run never
landed before the crash** (no post-13:26 prod artifacts). The base-scope prod
certificate (219 modules, zero/zero) STANDS as banked.

### 7.2 THE SELF-CHECK, ONCE, ON THE FINAL CHECKER BUILD — **PASS**

- ONE invocation, timed: `lake env lean --run scripts\N1Audit\N1AuditThrowaway.lean`,
  unique log `Temp\opencode\n1_selfcheck_R.log`, elapsed 11418 s (~3h10;
  co-resident machine under load from the tau-pilot workstream).
- The prior session had extended BOTH drivers (13:26) to import
  `CoveringLemma` + `S12Covering`, so this self-check ran over the EXTENDED
  environment: `constCount=9251` (+412), both extended modules loaded,
  `headlinesMissing=[]` — all 370 headlines resolved for the first time.
- Verdict: **`SELF-CHECK: PASS — the deliberate path was caught`**;
  `r1Defects=1` (exactly `throwaway_smuggle <- ToyNPneCoNPCanary via value
  (direct)`, the planted smuggle), `r2Defects=0`. The Lean-4.36
  `value? (allowOpaque := true)` fix is re-verified on the final checker build
  (N1DepAudit.olean 8:51:07 over source 8:50:56).
- The canary's theorem-user list over the extended environment grew by exactly
  the planted entry: `complement_seal_chain` (type-visible) +
  `throwaway_smuggle` (smuggle) = the expected delta of 2.
- **Extended-scope defect coverage as a by-product:** the throwaway driver runs
  the SAME checker (`auditRun`) over its whole environment, so R1 (the full
  17-head hypothesis-only inventory) and R2 (the whole-environment discharge
  scan) ran over `CoveringLemma` + `S12Covering` as well — **zero defects
  beyond the planted one**. The extended set's DEFECT audit is thereby covered;
  the prod CLOSURE/GRAPH artifacts (`n1_headline_closures.json`,
  `n1_deps_graph.json`) remain base-scope — a full extended prod re-run to
  regenerate them remains the main session's call.

### 7.3 THE CLEANUP RECEIPT (the throwaway artifacts only)

Deleted (6 files):
- `LeanReceipts/LeanReceipts/N1Throwaway.lean` (the throwaway module source;
  re-create verbatim from section 5 to re-run the self-check)
- `.lake/build/lib/lean/LeanReceipts/N1Throwaway.olean` / `.olean.hash` /
  `.ilean` / `.ilean.hash` / `.trace`

Untouched (the never-delete set): the banked report (this file),
ALL graph artifacts in `watson_n1_graph\` (including the new extended-environment
`n1_audit_throwaway.json`; its 8:33 base-scope predecessor preserved at
`Temp\opencode\n1_closeout_prev_throwaway_0833.json`), all scripts (the
`N1Audit` drivers + the Probe probes + every `PrintAx*`).

### 7.4 THE FINAL AUDIT STATUS

**CLEAN.** The dependency non-interference certificate now covers:
- the base-scope prod run (219 record modules, 8839 constants, 370 headlines —
  zero R1 defects, zero R2 defects), log-verified complete;
- the extended set's defect scan (`CoveringLemma` + `S12Covering`, 9251
  constants, 370/370 headlines resolved — zero R1 defects beyond the planted
  self-check smuggle, zero R2 defects);
- the checker's self-verification on the final build (PASS, over the extended
  environment).

Residual for the main session (its call, not done here): ONE extended prod
re-run to regenerate the closure/graph artifacts over the extended environment
(only needed if the closures artifact must itself name the extended headlines;
the defect verdicts are already banked above). No P vs NP claim: the audit is
about the record's own hygiene — the filters remain filters. Circle.
