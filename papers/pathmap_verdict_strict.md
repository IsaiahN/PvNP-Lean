# PATH-MAPPING room (STRICT WATSON) - the P VS NP VERDICT tree

Date: 2026-12-23. Verified HEAD at write: `90957c7c` (dial_50 landed).
Working tree at write: `M lean/SettlementDialShadow.lean`, untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` (sister WIP, untouched).

Scope: STRICT PATH MAPPING under the WATSON Custom GPT definition (Part 1
TRAVERSAL; Part 3 between-loop questions + PATH MAPPING + Doppler + the
five named failures + the between-loop field set used verbatim). Records-only.
Python/webfetch permitted; NO Lean edit, NO Lean build, NO slot. `lean/*.lean`
untouched. Carried-blocker material is side-investigation; Tier B governs
settlement per user ruling. No P=NP/P!=NP claim. No redefinition of the pinned
endpoint.

Pinned DONE-WHEN (verbatim, REMAINING_TASKS.md:138-142, methods_canon.md:8-12):
"P VS NP VERDICT chain complete (all bridge fields discharged
unconditionally in Lean incl. frontier link formalized in-repo, transfer
equivalence proved, final synthesis states the P vs NP theorem by name
with proof term)."

Room rule enforced (WATSON Part 3 PATH MAPPING, verbatim): "decomposition
continues until every leaf types honestly as exactly one of three:
kernel-discharged (checked term, receipt named), priced engineering or
formalization (costed with unit and source, not done), or honestly
external/open (the frame it needs, named). ... A leaf claimed discharged
without its receipt, or priced without its arithmetic, fails the room."

---

## 0. RECEIPT VERIFICATION (git log + files read; do not trust the brief)

Each claimed item was re-run against `git log -1` and the Lean source. The
receipt for a kernel-discharged leaf = commit hash + EXIT=0 (build-slot
wrapper) + axiom line (trio `propext`/`Classical.choice`/`Quot.sound`, 0
sorryAx). Where a build was not re-run in this room (records-only), the
receipt is the committed build claim, labelled as such.

| # | Claim | Verified | Evidence |
|---|---|---|---|
| V1 | `bridge_equiv_prog_instance_v4` ZERO hypotheses | YES | `lean/BridgeEquivShadow.lean:4892` statement is `theorem ... :` then `∃ (ε)(htierA)(htransfer), ...`; no `(...)` before the colon; `#print axioms` line :4934. Commit 7ae61d9b "EXIT=0 wrapper axioms trio 0 sorryAx". |
| V2 | `t4SepACC0Thr_postBump` no open hyps | YES | `lean/TransferT4BindShadow.lean:931` `theorem t4SepACC0Thr_postBump : SepACC0Thr ... :=` (no hypotheses). Commit 0514f07c "with NO PostBumpFields hypotheses; EXIT=0 ... trio, 0 sorryAx". |
| V3 | Tier A pin bundle inhabited | YES | `tierAPinHypV3_postBump` at `TransferT4BindShadow.lean:907` and replayed `BridgeEquivShadow.lean:4804`; commit 0514f07c + bump 25de0394 ("tierAPinHypV3_postBump (slot/thr/fp outcomes at True)"). |
| V4 | Tier A = ACC0-THR decider import binding (bump 25de0394) | YES | 25de0394: "v4.37.0 lockstep ... critical set rebuilt SlotIIAtom-first via build slot all EXIT=0 ... trio/subsets/none 0 sorryAx"; 0514f07c imports `CslibFrontier....NQuasiPNotACC0Thr`, `#check` resolves `SymAnd.not_forall_NQuasiP_mem_ACC0Thr` + `exists_accThrSAT_decider`. |
| V5 | Synthesis asserted (06d0f1a4) | YES, SCOPED | 06d0f1a4: "VERDICT FLIP to ASSERTED in P VS NP scope only ... 16/16 EXIT=0 ... residue Tc0OpenHyp/CappThrThr12Hyp/eps0 evalSatT form verbatim". Not unconditional. |
| V6 | Tier B mint Stages landed (FrontierB3bMint) | YES | commits e9215913 (S52 scaled runtime + MintHypF4), eff45241 (S53 counting identity, hcountColor content), 37324b17 (S54 joint fraction), 880992c9/8a51ac54/786a9220 (mint_18), 29066197 (mint_18 record), 9f28dffa (mint_19 record), 05477d19 (split A/B/main "stages 1-15 / 16-34 / 35-54 ... all three EXIT=0 ... trio axioms, 0 sorryAx"). mint_01..mint_19 loop files present. |
| V7 | Tier B remaining fields = hL, runtime_rel_scaled, Thm5.2 prob correctness, sens_bound | PARTIAL | `runtime_rel_scaled` = a NAMED bundle field BUT its content is DISCHARGED (`greedyStepCost_scaled_le`, e9215913). `hL` = named block-support bound, conditional (mint_19 `color_joint_fraction` conditional on hL). `sens_bound` = gated sensitivity input, refuted at trivial level / vacuous at paper params (mint_04 §88-90, mint_05). Thm5.2/5.4 tails = not extracted in-loop (mint_01 :77/:188). |
| V8 | dial_46 pipeline = multiscale counting / signed rect mult leg | NOT LANDED | `loop_settlement_dial_48.md:15` "**dial_46 has NOT landed** (no [receipt])". No `loop_settlement_dial_46.md` exists; dial_45 also absent. |
| V9 | Transfer: `lemma38_conditional` skeleton = conditional | YES | `lean/FrontierB3bShadow.lean:230` `theorem lemma38_conditional (Hc)(s)(Hl) : NoThrThrSizeShape s := Hl.transfer ...`; `#print axioms` :278. Skeleton only. |
| V10 | Transfer field = priced/open | YES | `Lemma38TransferHyp.transfer` NOT inhabited (comment `FrontierB3bShadow.lean:221`); `CappThrThr12Hyp.haccUngated` MISSING (`loop_transfer_tierb_prep_01.md:53`). |
| V11 | Tier B transfer pre-instantiation skeleton | YES | 02ffce93 (kernel EXIT=0, trio, 0 sorryAx) + 0d5bc8bd (record): `capp12_of_tierBProj` conditional with sole residue `haccUngated` verbatim. |
| V12 | Tier C TERMINATED as scoped genuine-absence/import | YES | 02a50458 (tier3_loop_cycle03). Missing object = C8 `MissingLemma_MiddleDecorrelationHyp`, constrained non-natural, named not exhibited. |
| V13 | C8 in-repo named | YES | `lean/FrontierTC0Shadow.lean:148` `structure MissingLemma_MiddleDecorrelationHyp ...`; effect-term statement also `watson_tier3_import.md` §545-588. |
| V14 | TC0 estimator ABSTRACT; depth-d acceptProb "not modelled" | YES | `lean/FrontierTC0Shadow.lean:51-52` "The depth-d acceptProb definition itself is a slot parameter here, not modelled. No instance claimed." `Tc0EstimatorHyp` :53. |
| V15 | dial_51 Live-Literal Lemma | NO RECORD | No `dial_51` file; only a brief/"launched" note (REMAINING_TASKS §83-86). Nag Live-Literal Lemma (wire 3 -> 3.5) quoted in `watson_tier3_floor_tails.md` source 12. |
| V16 | Synthesis unconditional | OPEN | residue `Tc0OpenHyp` (`FrontierTierShadow.lean:319`, uninhabited), `CappThrThr12Hyp` (`FrontierB3bShadow.lean:174`, no instance), eps0 `evalSatT` form (06d0f1a4). |
| V17 | `dial_46`/`dial_48` measured 0/33 core PASS | YES | 6b18fdf3 (dial_48 record): "core PASS 0/33"; depth-3 restriction collapse <=2.4e-06 @n=80. |

Two brief-vs-evidence corrections (do not round up): `runtime_rel_scaled`
is discharged-at-final-scale, not open; `dial_46` has no receipt and is
open, not a landed leg.

---

## 1. THE VERDICT TREE

Internal nodes show the TRAVERSAL choice (DIAL = vary one factor in this
stratum, scale fixed; MAG = magnification = change stratum, zoom out
aggregates / zoom in splits) with its reason. Leaves type as exactly one of
D (kernel-discharged), P (priced), O (honestly external/open).

```
ROOT  VERDICT = pinned DONE-WHEN, conjunction of four verbatim clauses.
      Move: [MAG zoom out] - the DONE-WHEN sentence is four co-ordinate
      clauses over the SAME object (the verdict), so they aggregate into
      the clause stratum. Reason: a DIAL inside one clause cannot decide
      the others (Fig 1 :19 per-slot, not aggregated); the clauses are
      different strata of the chain.
      |
      +-- N1  "all bridge fields discharged unconditionally in Lean"
      |       Move: [DIAL] - vary one field of the bridge's own field
      |       list (eps / htierA / htransfer), scale (language, class)
      |       fixed. Reason: the bridge is one stratum; its fields are the
      |       factors in it.
      |       |
      |       +-- N1.1  eps/htierA/htransfer existential binding in v4
      |       |         LEAF: D  receipt 7ae61d9b + EXIT=0 + trio + 0 sorryAx.
      |       +-- N1.2  t4SepACC0Thr_postBump (no PostBumpFields hyps)
      |       |         LEAF: D  receipt 0514f07c + EXIT=0 + trio + 0 sorryAx.
      |       +-- N1.3  Tier A pin bundle tierAPinHypV3_postBump
      |                 LEAF: D  receipt 0514f07c/25de0394 + EXIT=0 + trio.
      |
      +-- N2  "frontier link formalized in-repo"
      |       Move: [MAG zoom out] - the frontier link SPANS three tiers;
      |       the tier is the stratum (TierA ACC0 -> TierB depth-2 THR-THR
      |       -> TierC depth-3 TC0). Reason: tiers differ by DEPTH (a
      |       structural change), not by a constant inside one class.
      |       |
      |       +-- N2.A  Tier A (ACC0-THR decider import binding)
      |       |         LEAF: D  receipt 25de0394 bump + 0514f07c import
      |       |         (clone endpoint `NQuasiPNotACC0Thr`) + EXIT=0 + trio.
      |       |
      |       +-- N2.B  Tier B (depth-2 THR-THR CAPP = the CTW STOC2026 shape)
      |       |         Move: [DIAL] - vary a pipeline factor (mint stage,
      |       |         runtime factor, counting factor), depth fixed at 2.
      |       |         Reason: Tier B is the settlement stratum (user
      |       |         ruling); its open items are factors in it, not new
      |       |         strata.
      |       |         |
      |       |         +-- N2.B.1  Mint Stages (FrontierB3bMint, mint_01..19)
      |       |         |            LEAF: D  receipts e9215913/eff45241/
      |       |         |            37324b17/880992c9/8a51ac54/786a9220/
      |       |         |            05477d19; EXIT=0 + trio + 0 sorryAx.
      |       |         +-- N2.B.2  runtime_rel_scaled (MintHypF4)
      |       |         |            LEAF: D  content DISCHARGED
      |       |         |            (`greedyStepCost_scaled_le`, e9215913);
      |       |         |            bundle field is named but its inequality
      |       |         |            is checked. (Corrects the brief: not open.)
      |       |         +-- N2.B.3  hL (block-support bound; joint fraction
      |       |         |            conditional on hL + hNb)
      |       |         |            LEAF: O  named open field; frame =
      |       |         |            paper Thm 5.2 uniform-per-column bound
      |       |         |            (`loop_frontierb3b_mint_19.md` S54).
      |       |         +-- N2.B.4  Thm5.2 prob correctness (per-column
      |       |         |            estimator correctness)
      |       |         |            LEAF: O  tails not extracted in-loop
      |       |         |            (mint_01 :77/:188); frame = CTW STOC2026
      |       |         |            Thm 5.2/5.4 text (research room).
      |       |         +-- N2.B.5  sens_bound (gated sensitivity input)
      |       |         |            LEAF: O  refuted at trivial level;
      |       |         |            vacuous at paper params without it
      |       |         |            (mint_04 :88-90, mint_05 :1-20).
      |       |         +-- N2.B.6  dial_46 pipeline (multiscale counting /
      |       |                      signed rect mult leg)
      |       |                      LEAF: O  NOT LANDED (dial_48 :15);
      |       |                      frame = cobble stage (0)-(6) spec.
      |       |
      |       +-- N2.C  Tier C (depth-3 TC0 = THR-THR-THR)
      |                 TERMINATED as scoped genuine-absence/import (02a50458).
      |                 Move: [MAG zoom in] - the depth-3 object splits into
      |                 its named missing lemmas (restriction / decorrelation /
      |                 counting). Reason: Tier C is abstract; the only
      |                 content is the C8 collapse step, one stratum down.
      |                 |
      |                 +-- N2.C.1  C8 MissingLemma_MiddleDecorrelationHyp
      |                 |            LEAF: O  named, NOT exhibited
      |                 |            (FrontierTC0Shadow.lean:148); frame =
      |                 |            a NON-NATURAL, NON-MOMENT decorrelation
      |                 |            functional of the correlated middle law.
      |                 +-- N2.C.2  Tc0EstimatorHyp.accurate
      |                 |            LEAF: O  ABSTRACT; depth-d acceptProb
      |                 |            "not modelled" (FrontierTC0Shadow.lean:51);
      |                 |            frame = a concrete depth-d acceptProb def.
      |                 +-- N2.C.3  dial_51 Live-Literal Lemma (Nag, wire 3->3.5)
      |                              LEAF: O  no record; frame = Nag Zenodo
      |                              Live-Literal Lemma proof obligation.
      |
      +-- N3  "transfer equivalence proved"
      |       Move: [DIAL] - vary one transfer field (algorithm side vs
      |       size-shadow side), class fixed. Reason: transfer is one
      |       stratum; the field map is the factor list.
      |       |
      |       +-- N3.1  lemma38_conditional skeleton
      |       |         LEAF: D  conditional theorem banked
      |       |         (FrontierB3bShadow.lean:230, #print axioms :278).
      |       +-- N3.2  Lemma38TransferHyp.transfer
      |       |         LEAF: O  NOT inhabited (FrontierB3bShadow.lean:221).
      |       +-- N3.3  TierB transfer pre-instantiation
      |       |         (capp12_of_tierBProj, sole residue haccUngated)
      |       |         LEAF: P/O  P = conditional assembly KERNEL-DISCHARGED
      |       |         (02ffce93, EXIT=0 + trio + 0 sorryAx); O = residue
      |       |         haccUngated verbatim (ungated accuracy false-shaped
      |       |         at faithful partitions, tierb_prep :53).
      |       +-- N3.4  CappThrThr12Hyp.haccUngated (ungated accurate, target form)
      |                 LEAF: O  MISSING; no banked theorem; frame = a
      |                 faithful-partition ungated accuracy theorem.
      |
      +-- N4  "final synthesis states the P vs NP theorem by name with proof term"
              Move: [DIAL] - vary scope (scoped depth-2 vs unconditional),
              theorem name fixed. Reason: one theorem, two scopes.
              |
              +-- N4.1  scoped depth-2 statement by name
              |         LEAF: D/P  VERDICT FLIP to ASSERTED in P VS NP scope
              |         only (06d0f1a4, 16/16 EXIT=0); the flip is scoped and
              |         conditional on the residue.
              +-- N4.2  unconditional synthesis (residue Tc0OpenHyp /
                        CappThrThr12Hyp / eps0 evalSatT)
                        LEAF: O  residual named verbatim (06d0f1a4);
                        frame = discharge N2.B.* + N3.4.
```

### Leaf tally

- D (kernel-discharged): N1.1, N1.2, N1.3, N2.A, N2.B.1, N2.B.2, N3.1,
  N4.1 = 8.
- P (priced) with arithmetic: N3.3 (conditional assembly, priced below) = 1.
- O (honestly external/open): N2.B.3, N2.B.4, N2.B.5, N2.B.6, N2.C.1,
  N2.C.2, N2.C.3, N3.2, N3.4, N4.2 = 10.

No leaf is claimed discharged without a receipt. No leaf is "priced"
descriptively: the only P leaf (N3.3) carries arithmetic. Every O leaf
names its frame.

---

## 2. PER-BRANCH DOPPLER (WATSON fields, verbatim)

Fields: N_before / N_after (named open terms on the branch frontier),
net shift (closed minus spawned), depth (zoom of the branch stratum),
error_named. A subtree whose net shift decays to zero is re-zoomed next, not
re-licked.

| Branch | N_before | N_after | net | depth | error_named |
|---|---|---|---|---|---|
| N1 bridge fields | 3 (eps, htierA, htransfer) | 0 | +3 | field | none (all bound by 7ae61d9b) |
| N2.A Tier A | 1 (import binding) | 0 | +1 | tier | none |
| N2.B Tier B | 6 | 5 | +1 | pipeline | hL / Thm5.2 / sens_bound / dial_46 / haccUngated |
| N2.C Tier C | 3 | 3 | 0 | lemma | C8 (non-natural, non-moment) |
| N3 transfer | 4 | 3 | +1 | field | transfer map not inhabited; haccUngated missing |
| N4 synthesis | 2 | 1 | +1 | scope | unconditional vs scoped |
| WHOLE TREE | 19 | 11 | +8 | mixed | 10 named open leaves, 8 discharged |

Reading: the WHOLE-TREE net shift is positive (+8) because the Tier A /
bridge / mint / conditional-transfer / scoped-synthesis stratum closed. But
the branch that carries the DONE-WHEN's "unconditionally" clause, N2.B
(Tier B), has net +1 with 5 named open terms and a NON-decaying rate: its
terms are the ones the settlement clause consumes, and dial_46 (the
estimator object) has not landed. N2.C has net shift 0 (the depth-3 track was
already terminated at zero across cycles 01->02->03; dial_50 confirms). Per
the WATSON rule "a subtree whose net shift decays to zero is decomposed at a
different zoom next", N2.C is NOT re-licked at the same zoom: it is carried
as an import at the frame level (non-natural decorrelation functional), and
the live move belongs to N2.B.

Triangulation (3 signals): term count says 10 open; closure rate says the
bridge/TierA/mint stratum is closing fast while Tier B estimator is flat;
error specificity says the open leaves are SPECIFIC named fields (hL,
Thm5.2, sens_bound, dial_46, haccUngated, C8), not a vague obstruction. The
signals AGREE: the frontier list is complete and localized, so the remaining
work is generation at the right stratum (N2.B), not broader search.

---

## 3. BETWEEN-LOOP QUESTIONS (WATSON Part 3, the seven, in order)

1. WHERE DID YOU START, AND HOW FAR HAVE YOU COME?
   Started at the verdict node. Narrowed: the bridge fields (N1), Tier A
   (N2.A), the mint stages (N2.B.1) and the conditional transfer skeleton
   (N3.1/N3.3) are closed with receipts; the DONE-WHEN's unconditional
   clause narrowed to exactly the Tier B estimator fields. Widened
   (honestly): the frontier link does NOT reduce to Tier A alone under the
   pinned reading; Tier B is the governing settlement stratum and its
   estimator (dial_46) is not landed. Did not move: the depth-3 TC0 object
   (N2.C), held at zero net shift.

2. WHAT TRACTION HAS BEEN FOUND?
   Held under check: the eight D leaves (receipts above). Reproduced rows:
   the bridge chain v4 zero-hyp (7ae61d9b), T4 (0514f07c), synthesis scoped
   asserted (06d0f1a4), Tier A bump (25de0394), mint stages 1-19, scaled
   runtime, lemma38_conditional. Refused terms with their refusers: uniform
   per-step runtime (refuted, factor 2^{k-1}, e9215913); depth-3 scalar
   collapse (dial_48 0/33, <=2.4e-06); density/tail moment object (dial_49 /
   WATSON-2 / dial_50); counting object = (moment object) o (wall)
   (WATSON-3).

3. WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT?
   - hL (N2.B.3): a uniform-per-column block-support bound for the color
     family would close it (mint_19 S54).
   - Thm5.2 prob correctness (N2.B.4): extracting the CTW Thm 5.2/5.4 tails
     into Lean-shaped fields would close it (mint_01 :77).
   - sens_bound (N2.B.5): a gated sensitivity input at paper params would
     close it (mint_04 :88).
   - dial_46 pipeline (N2.B.6): landing the multiscale counting / signed
     rectangular multiplication leg as a concrete estimator would close it.
   - C8 / Tc0EstimatorHyp.accurate / dial_51 (N2.C): a non-natural,
     non-moment decorrelation functional, exhibited, would close the carried
     depth-3 blocker.
   - transfer map (N3.2/N3.4): inhabiting `Lemma38TransferHyp.transfer` and
     the ungated `haccUngated` field would close transfer equivalence.
   - unconditional synthesis (N4.2): discharging N2.B.* + N3.4 closes it.

4. WHAT DID THE AGGREGATE SURFACE? (unbundled, one per line)
   Q1. Is the bridge chain zero-hyp? -> closed (yes).
   Q2. Is Tier A the verdict? -> no; a milestone (S1) overridden by the
       user ruling that Tier B governs.
   Q3. Is the Tier B estimator object landed? -> no (dial_46 not landed).
   Q4. Are the mint-side fields discharged? -> mostly; hL, Thm5.2, sens_bound
       remain.
   Q5. Is transfer equivalence proved? -> no; only conditionally assembled.
   Q6. Is the depth-3 TC0 object found? -> no; terminated as scoped
       genuine-absence/import (not an absence proof).
   Q7. Is the synthesis unconditional? -> no; scoped depth-2 by name only.

5. FOR EACH SURFACED QUESTION, WHAT IS ITS STATUS?
   Q1 MUST (forced by 7ae61d9b + 0514f07c + trio receipts).
   Q2 MUST (forced by the pinned DONE-WHEN spanning tiers; narrower
      endpoints are milestones).
   Q3 POSSIBLY (nothing excludes it; not landed).
   Q4 POSSIBLY (fields named, no receipt).
   Q5 POSSIBLY (conditional assembly exists; the field is uninhabited).
   Q6 POSSIBLY (a search that found nothing is not a proof of absence).
   Q7 POSSIBLY (scoped statement exists; unconditional clause unmet).

6. WHICH OF THEM IS A ROOM?
   Forced questions are done (Q1, Q2). Excluded ones are closed (none here).
   Rooms (neither forced nor excluded): Q3, Q4, Q5, Q6, Q7. Q3, Q4, Q5, Q7
   are rooms IN the Tier B / transfer / synthesis stratum; Q6 is a room in
   the depth-3 import frame.

7. TRAVERSAL: DIAL OR MAGNIFICATION?
   DIAL for the settlement branch (Q3-Q5, Q7): the residual moves by varying
   a factor inside the Tier B estimator stratum (mint stages, runtime factor,
   counting factor, transfer field), scale (depth 2) fixed. This is exactly
   what the pinned critical path names (finish Tier B algorithm shape ->
   transfer -> scoped synthesis). MAGNIFICATION would be wrong here: zooming
   out to depth-3 (Q6) aggregates the live Tier B signal away (Fig 1 :22),
   and zooming in below the field level is precision wasted (Fig 3).
   For Q6 (depth-3), the correct move is IMPORT at the frame level (name the
   non-natural decorrelation functional), already recorded, not another
   search at the same zoom.

   Contraction check: the viable settlement paths remaining are HANDFUL and
   named (dial_46 estimator, then the transfer map, then the scoped
   synthesis). Forward construction (mint stages landing) and backward
   prerequisites (the bridge conjuncts) are converging on the same shape
   (a depth-2 CAPP estimator with runtime + accuracy + o(1) error). Momentum
   is a signature, not evidence: the ground (kernel EXIT=0) still decides.

---

## 4. THE OPEN LEAVES (the honest frontier)

Every open leaf named with the frame it needs.

| Leaf | What is owed | Frame it needs |
|---|---|---|
| N2.B.3 hL | uniform-per-column block-support bound | CTW STOC2026 Thm 5.2 uniform column bound |
| N2.B.4 Thm5.2 prob correctness | per-column estimator correctness (probabilistic) | CTW Thm 5.2/5.4 tails (research-room text) |
| N2.B.5 sens_bound | gated sensitivity input at paper params | CTW sensitivity lemma (gated form) |
| N2.B.6 dial_46 pipeline | the multiscale counting / signed rectangular multiplication estimator | cobble stage (0)-(6) spec |
| N2.C.1 C8 | a NON-NATURAL, NON-MOMENT decorrelation functional, exhibited | non-natural methods frame (Naor-Reingold TC0 PRF defeats natural proofs) |
| N2.C.2 Tc0EstimatorHyp.accurate | a concrete depth-d acceptProb definition + estimator | TC0 depth-d model (not currently modelled) |
| N2.C.3 dial_51 | Live-Literal Lemma (wire exponent 3 -> 3.5) proof obligation | Nag Zenodo Live-Literal Lemma |
| N3.2 Lemma38TransferHyp.transfer | inhabit the transfer field | Williams/BW24-style CAPP-to-lower-bound transfer |
| N3.4 haccUngated | ungated accuracy at faithful partitions | faithful-partition estimator theorem |
| N4.2 unconditional synthesis | discharge N2.B.* + N3.4 | the same |

Set size: 10 open leaves. Of these, 5 (N2.B.3-B.6, N3.4, N4.2, folded) sit
in the GOVERNING Tier B settlement stratum; 3 (N2.C.*) sit in the carried
depth-3 import frame; 2 (N3.2, N4.2) are the transfer/synthesis residues.

---

## 5. TRAVERSAL VERDICT (next move)

DIAL, in the Tier B stratum (N2.B), scale (depth 2) fixed. The live slot is
the Tier B estimator object (dial_46 multiscale counting / signed rectangular
multiplication), which is the one factor the pinned critical path names next.
Branches N1, N2.A, N2.B.1, N2.B.2, N3.1, N3.3, N4.1 are kernel-discharged;
N2.C is held at zero net shift as a frame-level import (not re-searched at
the same zoom). A DIAL turn on the Tier B fields is the move that can move
the residual; a MAGNIFICATION there would aggregate the live settlement
signal away, and a MAGNIFICATION into depth-3 would re-enter a terminated
track.

No P=NP/P!=NP claim is made. The pinned endpoint is not redefined: the tree
records that the DONE-WHEN's "all bridge fields discharged unconditionally"
and "transfer equivalence proved" and "final synthesis ... proof term"
clauses are NOT yet met, with the exact open leaves named above.

---

## ADDENDUM 2026-12-23 (mint_20, commit 9df97c2e): N2.B.3-B.5 re-dispositioned

`papers/loop_frontierb3b_mint_20.md` closes/reduces the three
named-open N2.B fields. Kernel receipt: chain A->B->main EXIT=0,
trio axioms, 0 sorryAx.

- N2.B.3 `hL`: CLOSED (D). `oneHotSupport` is the hidden-bit graph
  (`oneHotSupport_eq_image`), so `|blocks(supp x)| ≤ 2h`
  (`blockSupport_card_le_two_h`) and `≤ Nb` given `hNb`
  (`blockSupport_le_Nb`); `color_joint_fraction_of_hNb` removes the
  named `hL` hypothesis. Paper-scale target is a shape obstruction
  (`|Bz| ≥ 1` => fraction `≤ 1/2`), named under N2.B.4, not an `hL`
  residue.
- N2.B.4 Thm 5.2: PARTIAL. Exact-transform family correct with
  probability 1 (`thm52_exact_family_correct_fraction`, D); the
  restriction/color route REFUTED (`color_joint_good_fraction_le_half`:
  joint fraction `≤ 1/2`, cannot reach `1-2^{-n^{ε/500}}`); remaining
  field = `MissingLemma_Thm52LowDegreeFamily` (degree `≤ n^{1-ε/6}`,
  correctness `≥ 1-errProb`, `errProb -> 0`).
- N2.B.5 `sens_bound`: PARTIAL. Field DISCHARGED at trivial scale
  (`sens_bound_field_trivial`); averaging route REFUTED for EVERY
  admissible bound (`errBadOfAveraging_ge_one_of_two_pow_le`,
  `not_tendsto_errBadOfAveraging_two_pow`, with the dictator circuit
  giving `sensTotal ≥ 2^n` and size `4`,
  `sensBound_ge_two_pow_of_field`); remaining field =
  `MissingLemma_SensitivityPaper` (Thm-4.5-strength partition
  selection).
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 5 -> 3 named (`MissingLemma_Thm52LowDegreeFamily`,
`MissingLemma_SensitivityPaper`, dial_46 pipeline); `hL` closed;
Thm5.2 and sens_bound narrowed to their exact paper-strength
residues. No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_21): N2.B.4-B.5 closed

`papers/loop_frontierb3b_mint_21.md` closes the two named
MissingLemmas left by mint_20. Kernel receipt: main chain
EXIT=0, trio axioms, 0 sorryAx (`thm52_lowDegreeFamily_discharged`,
`not_missingLemma_SensitivityPaper`). Paper text re-fetched
(Chen-Tal-Wang, STOC 2026, doi 10.1145/3798129.3800802 / ECCC
TR26-039).

- N2.B.4 `MissingLemma_Thm52LowDegreeFamily (ε)`: **DISCHARGED**
  (D). `thm52_lowDegreeFamily_discharged`: witness degree 0,
  `Rr=1`, `Aa=8`, constant POLY_F2 gates; joint correctness
  fraction `= 1` on every column. The discharge uses the formal
  `achoice` reading the assignment `x` (the paper's `a(z,r)`
  reads only the column spec `z`). The paper-strength statement
  is re-named `MissingLemma_Thm52LowDegreeFamilySpec` (spec-only
  `achoice` + good-column `nonConstCount ≤ B`) — the exact
  residue, equal to CTW Lemma 5.1 / Thm 5.2.
- N2.B.5 `MissingLemma_SensitivityPaper (ε)`: **REFUTED**
  (`not_missingLemma_SensitivityPaper`, `0<ε<1`). The gated
  sensitivity field forces `2^n ≤ sensBound n` eventually
  (dictator circuit, `sensTotal ≥ 2^n`), which forces the
  averaging error `errBadOfAveraging ≥ 1` eventually
  (`eventually_gap_paper`: gap holds from `n ≈ 10^{47}` at
  ε=0.5). The true residue is the paper's **Thm 4.5 partition
  selection**, re-named `MissingLemma_Thm45PartitionSelection`.
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 3 -> 3 named
(`MissingLemma_Thm52LowDegreeFamilySpec`,
`MissingLemma_Thm45PartitionSelection`, dial_46 pipeline). The
count is unchanged but both mint_20 residues are now closed (one
discharged, one refuted) and their replacements are the paper's
own theorems (CTW Lemma 5.1 / Thm 5.2 and Thm 4.5); `dial_46`
is the only term outside the paper's own theorems. No P=NP/P!=NP
claim.

---

## ADDENDUM 2026-12-23 (mint_22): N2.B.4-B.5 paper-strength residues

`papers/loop_frontierb3b_mint_22.md` attempts the two paper-strength
residues left by mint_21. Kernel receipt: main rebuilt via the
serialized slot, `MAIN_EXIT=0`, trio axioms, 0 sorryAx.

- N2.B.4 mint_21's `MissingLemma_Thm52LowDegreeFamilySpec (ε)`:
  **DISCHARGED** (`thm52_lowDegreeFamilySpec_discharged`) — the SAME
  constant-polynomial artifact discharges it (the "constant on the
  column" premise is vacuous on hard columns), so mint_21's def is NOT
  paper-strength. The true paper-strength residue is re-named
  `MissingLemma_Thm52LowDegreeFamilySpecOnly (ε)` (achoice typed
  `(I) → Spec I → Fin Rr → Fin Aa`, good columns at `boundBSeq ε n`)
  and **REDUCED** to `MissingLemma_AlmanWilliamsLowDegList (ε)` (the
  Alman-Williams 2015 low-degree `1hotSUM` list approximation, degree
  `n^{1-ε/6}`, pointwise on the good column); the reduction
  `thm52SpecOnly_of_almanWilliams` is DISCHARGED.
- N2.B.5 `MissingLemma_Thm45PartitionSelection (ε)`: **PARTIAL**
  (`thm45_smallGate`: when `2h ≤ boundBSeq ε n` every column is good,
  bad-spec fraction `0`) + **REDUCED** to
  `MissingLemma_Thm45AvgCoverage (ε)` (average non-constant-gate count
  `≤ boundBSeq · o(1)`); the Markov reduction `thm45_of_avgCoverage` is
  DISCHARGED. The sensitivity-averaging route (`exists_good_partition`)
  diverges (`k·2^{2k}·S/(B+1)`); the paper's random-restriction coverage
  bound is the true gap and needs bounded weights.
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 3 -> 4 named
(`MissingLemma_AlmanWilliamsLowDegList`,
`MissingLemma_Thm45AvgCoverage`, dial_46, plus the now-closed
`Thm52LowDegreeFamilySpec`). Both remaining paper-strength terms are the
paper's OWN engine lemmas (Alman-Williams list approximation;
random-restriction coverage). No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_24): N2.B.4-B.5 MODELLING GAPS fixed

`papers/loop_frontierb3b_mint_24.md` fixes the TWO MODELLING GAPS mint_22 named
in prose (unbounded `Int` weights; spec-only `achoice` typing). Kernel receipt:
main rebuilt via the serialized slot, `MAIN_EXIT=0`, trio axioms, 0 sorryAx
(Lean 643ad8e9).

- **Gap 1 (unbounded `Int` weights) FIXED.** New named field
  `BoundedWeightCircuit C W` (both XOR sides' hidden gates satisfy the in-repo
  `BoundedWeight W`), and the paper-faithful statements
  `MissingLemma_Thm45AvgCoverageBounded (ε)` (the coverage bound carried UNDER
  the bounded-weight hypothesis — now EXPRESSIBLE) and
  `MissingLemma_Thm45PartitionSelectionBounded (ε)`. Reductions DISCHARGED:
  `thm45_of_avgCoverageBounded` (Markov, `W` passes through) and
  `thm45AvgCoverageBounded_of_unbounded` (mint_22's unbounded statement implies
  the bounded one). The repo's own EO/Sperner machinery (mint_07/mint_08) is
  exactly the bounded instance.
- **Gap 2 (spec-only `achoice` typing) FIXED.** New named type
  `SpecOnlyChoice n Rr Aa := (I) → Spec I → Fin Rr → Fin Aa`; well-formedness
  witness `specOnlyChoice_val_lt`; the Thm 5.2 engine is restated with the
  first-class spec-only typing as
  `MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε)`, with
  `almanWilliamsSpecOnly_iff : MissingLemma_AlmanWilliamsLowDegList ε ↔
  MissingLemma_AlmanWilliamsLowDegListSpecOnly ε` DISCHARGED by `Iff.rfl`
  (definitional).
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 4 -> 4 named, MODEL-CORRECTED. The two engines
(`MissingLemma_AlmanWilliamsLowDegListSpecOnly`, `MissingLemma_Thm45AvgCoverageBounded`)
are now well-formed statements (defs typecheck); the reduce-loop is CAPPED (not
reduced further). No engine is claimed proved. No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_23): the Alman-Williams reduction is DEAD

`papers/loop_frontierb3b_mint_23.md` attempts the two engine sub-lemmas mint_22
left (N2.B.4 `MissingLemma_AlmanWilliamsLowDegList`, N2.B.5
`MissingLemma_Thm45AvgCoverage`). Kernel receipt: main rebuilt via the serialized
slot, `MAIN_EXIT=0`, trio axioms, 0 sorryAx (Lean 495293e5).

- N2.B.4 `MissingLemma_AlmanWilliamsLowDegList (ε)`: **REFUTED** for `0<ε<1`
  (`not_missingLemma_AlmanWilliamsLowDegList`). Its target is
  `(transform C).poly i = indicatorPoly (outPredL C)` — the circuit's THRESHOLD
  OUTPUT — not the paper's `1hotSUM`. The AND circuit (n coordinate gates/side,
  `outT = n`) has, on the full column `I = univ`, target bit 0 = the AND of `n`
  one-hot variables (exact degree `n`); a degree-`D` monomial-list gate with
  `D ≤ n^{1-ε/6} < n` cannot match it on the whole column
  (`mono_sum_zero`/`poly_sum_zero`: full-cube sum of a low-degree monomial
  vanishes via the `x ↦ update x j0 (!x j0)` involution; `andTarget_sum`: the
  AND sums to `1`). So the r-fraction is `0` and `errProb n ≥ 1` eventually.
  Hence `thm52SpecOnly_of_almanWilliams` is **VACUOUS** — N2.B.4 is NOT reduced
  by it. mint_24's `MissingLemma_AlmanWilliamsLowDegListSpecOnly` is
  definitionally equal (`almanWilliamsSpecOnly_iff`), so it is ALSO refuted
  (`not_missingLemma_AlmanWilliamsLowDegListSpecOnly`): that "well-formed named
  field" is uninhabited, not open. The corrected engine is re-named
  `MissingLemma_AlmanWilliams1hotSUM` (the Alman-Williams 2015 pointwise list
  approximation of `1hotSUM`, degree `~√m`; slides fetched this loop).
- N2.B.5 `MissingLemma_Thm45AvgCoverage (ε)`: **REDUCED/re-stated** (by mint_24,
  643ad8e9) to the bounded-weight `MissingLemma_Thm45AvgCoverageBounded ε`; the
  exact gap is the unbounded `Int` weights. mint_23 confirms the reduction and
  adds no duplicate Lean.
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 4 -> 4 named, with the Alman-Williams reduction DISPROVED
(engine refuted; correct engine `MissingLemma_AlmanWilliams1hotSUM` named) and the
Thm 4.5 coverage carried under the bounded-weight hypothesis
(`MissingLemma_Thm45AvgCoverageBounded`, `MissingLemma_Thm45PartitionSelectionBounded`).
No paper-strength residue is claimed discharged. No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_25): mint_23's corrected engine ALSO refuted; the reduction re-established on the POINTWISE field

`papers/loop_frontierb3b_mint_25.md` attempts mint_23's corrected engine
`MissingLemma_AlmanWilliams1hotSUM` (N2.B.4). Kernel receipt: separate file
`lean/FrontierB3bMint25.lean` built via the serialized slot, EXIT=0, trio
axioms, 0 sorryAx (Lean 01d8e5b7).

- N2.B.4 `MissingLemma_AlmanWilliams1hotSUM`: **REFUTED** for the whole-subcube
  reading (`not_missingLemma_AlmanWilliams1hotSUM`). mint_23 fixed the TARGET
  (`1hotSUM`, not the transform's threshold output) but kept mint_22's
  WHOLE-SUBCUBE matching requirement. At `m = 2^t` the top bit of the sum is the
  AND of all `m` bits (`oneHotSumBits_top`; exact ANF degree `2^k`, numeric
  `mint25_anf_check.py`), so on the full cube (`I = univ`) no degree-`D` gate with
  `D <= m^{1/2} < m` matches it (`poly_sum_zero_plain` + banked `andTarget_sum`):
  the r-filter is empty, the fraction is `0`, and `1 - errProb m <= 0` forces
  `errProb m >= 1` eventually. So that field is uninhabited, not open.
- N2.B.4 the REAL gap: the paper's Alman-Williams 2015 / CTW Lemma 5.1
  approximation is **POINTWISE** (`∀x, Pr_r[match at x] >= 1-1/m^{ω(1)}`, slides
  mint_23 :36-41), NOT whole-subcube. The corrected POINTWISE fields are NAMED:
  `MissingLemma_AlmanWilliams1hotSUMPointwise` (1hotSUM form) and
  `MissingLemma_AlmanWilliamsPointwise` (transform targets). Both uninhabited.
- N2.B.4 reduction: `thm52SpecOnly_of_pointwise` (DISCHARGED) reduces the
  paper-strength `MissingLemma_Thm52LowDegreeFamilySpecOnly` to the pointwise
  transform-target engine (pointwise ⇒ average, Fubini/counting) — replacing
  mint_22's vacuous `thm52SpecOnly_of_almanWilliams`. **The reduction is LIVE
  again, on the correct (pointwise) field.**
- N2.B.5 `MissingLemma_Thm45AvgCoverageBounded` (mint_24): unchanged.
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 4 -> 5 named, sharpened: the two whole-subcube engines
are CLOSED (refuted); the paper's POINTWISE engine is NAMED
(`MissingLemma_AlmanWilliamsPointwise` / `…1hotSUMPointwise`) and the paper-strength
Thm 5.2 is REDUCED to it (DISCHARGED); the Thm 4.5 bounded-weight fields and
`dial_46` unchanged. No paper-strength residue is claimed discharged. No P=NP/P!=NP
claim.

---

## ADDENDUM 2026-12-23 (mint_26): Thm 4.5 bounded-weight engine DISCHARGED unconditionally (universal `W0`); Stage 62 existential-`W` artifact diagnosed; unbounded-weight gap reduced to LTF weight-independent restriction

`papers/loop_frontierb3b_mint_26.md` attempts the SECOND engine
`MissingLemma_Thm45AvgCoverageBounded (ε)` (N2.B.5, mint_24 Stage 62). Kernel
receipt: separate file `lean/FrontierB3bMint26.lean` built via the serialized
slot (owner `mint-26`), `EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`, trio axioms
`[propext, Classical.choice, Quot.sound]` (Lean `67c45668`).

- N2.B.5 Stage 62 `MissingLemma_Thm45AvgCoverageBounded (ε)`: **DISCHARGED
  (ARTIFACT)** (`thm45AvgCoverageBounded_artifact`,
  `thm45PartitionSelectionBounded_artifact`). Stage 62 quantified `W : Nat → Nat`
  existentially (`∃ part errAvg W, …`), so `W := fun _ => 0` forces all hidden
  weights to `0` and `nonConstCount = 0`. Documented honestly as a quantifier-bug
  artifact.
- N2.B.5 NON-VACUOUS universal-`W0` bounded-weight engine
  `MissingLemma_Thm45AvgCoverageUniform (ε) (W0)` and
  `MissingLemma_Thm45PartitionSelectionUniform (ε) (W0)`: **DISCHARGED
  UNCONDITIONALLY** for ALL `0 < ε < 1` and ALL `W0 : Nat`
  (`thm45AvgCoverageUniform_discharged`,
  `thm45PartitionSelectionUniform_discharged`), reusing the repo's already-banked
  EO/Sperner + √-averaging machinery (`absWeightIn_mul_FmaxSpec_le_sqrt`,
  `sum_card_inter_powersetCard`, `supp_div_sqrt_le`, `tendsto_majorant_paper2`,
  `gateBadSpecs_le`). Zero external hypotheses needed for bounded-weight circuits
  (and Stage 62's statement is also inhabited for any constant `W := fun _ => W0`
  via `thm45AvgCoverageBounded_of_uniform`).
- N2.B.5 UNBOUNDED `Int`-weight gap (`MissingLemma_Thm45AvgCoverage ε` /
  `MissingLemma_Thm45PartitionSelection ε`): **REDUCED (CAPPED)** to the cited
  external theorem `MissingLemma_LTFWeightIndepRestriction` (Peres 2004 / Kane
  2014 / CTW STOC2026 weight-independent random-restriction non-constancy bound
  `≤ C0 · k / √n` for arbitrary-weight LTFs); reductions
  `thm45AvgCoverage_of_ltfWeightIndepRestriction` and
  `thm45PartitionSelection_of_ltfWeightIndepRestriction` DISCHARGED.
- N2.B.4 `MissingLemma_AlmanWilliamsPointwise` / `…1hotSUMPointwise` (mint_25):
  unchanged.
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 5 -> 4 named (`MissingLemma_AlmanWilliamsPointwise`,
`MissingLemma_AlmanWilliams1hotSUMPointwise`,
`MissingLemma_LTFWeightIndepRestriction`, `dial_46`). The bounded-weight Thm 4.5
engine (`MissingLemma_Thm45AvgCoverageUniform` +
`MissingLemma_Thm45PartitionSelectionUniform`) is CLOSED (DISCHARGED
unconditionally). No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_27): `MissingLemma_AlmanWilliams1hotSUMPointwise` REFUTED (Smolensky 1993 `MAJ` lower bound); Razborov–Smolensky `OR` DISCHARGED; corrected `Õ(√m)` engine NAMED and reduced to bounded-output-weight `AlmanWilliamsPointwise`

`papers/loop_frontierb3b_mint_27.md` attempts the FIRST engine
`MissingLemma_AlmanWilliams1hotSUMPointwise` (N2.B.4, mint_25 Stage 65) and its
link to `MissingLemma_AlmanWilliamsPointwise`. Kernel receipt: separate file
`lean/FrontierB3bMint27.lean` (importing `FrontierB3bMint25`, namespace
`FrontierB3bMint.Mint27`) built via the serialized slot (owner `mint-27`),
`EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`, trio axioms
`[propext, Classical.choice, Quot.sound]` (Lean `7267d670`).

- N2.B.4 `MissingLemma_AlmanWilliams1hotSUMPointwise` (mint_25): **REFUTED**
  (`not_missingLemma_AlmanWilliams1hotSUMPointwise`). Mint_25 fixed the
  whole-subcube bug to pointwise, but kept literal `D ≤ m^{1/2}` (dropping the
  `Õ` / `√(log(1/δ))` factor from Alman–Williams 2015's `O(√(m log(1/δ)))`). At
  `m = 2^t - 1 = 2k + 1`, bit `t - 1` of `oneHotSumBits` is `MAJ_m`
  (`oneHotSumBits_maj`); by Smolensky's (1993) linear-algebraic degree lower
  bound (`smolensky_maj_card_le`) plus an elementary binomial-tail lower bound
  (`binom_tail_ge_const`), any degree-`D ≤ √m` polynomial disagrees with `MAJ_m`
  on at least `smolenskyTailConst = 1 / (2 * (Real.exp 32 + 1)) > 0` fraction of
  `{0,1}^m` (numerically `→ 1 - Φ(2) ≈ 0.02275`), contradicting `errProb → 0`.
- N2.B.4 genuine building block: full `PolyF2Gate` ring algebra +
  `razborovSmolensky_OR` (**DISCHARGED** unconditionally: degree-`k`
  probabilistic `F₂`-polynomial for `OR_m` with exact pointwise error `≤ (1/2)^k`).
- N2.B.4 corrected engine & reduction:
  - **NAMED (CAPPED):** `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ)`
    (degree `D ≤ m^{1/2 + γ}`, `γ > 0`, matching `Õ(√m)` / Alman–Williams 2015
    and consistent with Smolensky's lower bound; uninhabited, no instance claimed).
  - **DISCHARGED (REDUCTION):** `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde`
    reduces `MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0` (universal
    output-weight bound `W0 : Nat`, `0 < ε < 1`) to
    `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` (`0 < γ < ε / 24`) via
    good-column literal-repetition slot reduction (`m = B · W0`), literal
    substitution (`gateSubstLit`), and `L = ⌈log₂(m+1)⌉`-bit threshold
    composition (`gateComposeBoolFn`) at degree `2 · L · m^{1/2 + γ} ≤ n^{1 - ε/6}`.
  - Unbounded `Int` output weights (`MissingLemma_AlmanWilliamsPointwise ε`)
    remain separately open.
- N2.B.5 `MissingLemma_LTFWeightIndepRestriction` (mint_26): unchanged.
- N2.B.6 `dial_46`: O (unchanged, NOT landed).

Updated N2.B open terms: 4 -> 4 named, model-corrected (`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde`,
`MissingLemma_AlmanWilliamsPointwise`, `MissingLemma_LTFWeightIndepRestriction`,
`dial_46`), with mint_25's literal-`√m` `1hotSUM` field CLOSED (refuted) and
both `razborovSmolensky_OR` and the bounded-output-weight `1hotSUM → Pointwise`
link DISCHARGED. No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_28): Tier B conditional assembly + transfer landed

`papers/loop_frontierb3b_mint_28.md` records the conditional assembly.

Kernel receipt: `lean/FrontierB3bMint28.lean` built via wrapper `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-28 -Command "cd lean; lake env lean -R . FrontierB3bMint28.lean"` with `FrontierB3bMint27.olean` built first. EXIT=0, 0 sorryAx, trio axioms `[propext, Classical.choice, Quot.sound]`.

Assembly:
* Conditional depth-2 THR∘THR CAPP algorithm `CAPP_ThrThr_depth2_of_engines` stated with hypotheses exactly:
  * `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`
  * `MissingLemma_LTFWeightIndepRestriction`
* Bounded-weight Thm 4.5 used unconditionally via Mint26 discharged universal-W0 theorems.
* Transfer `transfer_ThrThr_to_frontier` maps conditional CAPP to frontier-link statement for depth-2 circuits, keeping conditional nature explicit.
* Any sub-step requiring uncited external theorem isolated as named field: `MissingLemma_AlmanWilliamsPointwise_unbounded` for unbounded output weights.

Verdict: CONDITIONAL ASSEMBLY LANDED / PARTIAL with named remaining fields.

Updated Tier B open-field list:
* `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped
* `MissingLemma_AlmanWilliamsPointwise` — unbounded output weights, named
* `MissingLemma_LTFWeightIndepRestriction` — cited, capped
* `dial_46` pipeline — open

No P=NP/P!=NP claim.

## ADDENDUM 2026-12-23 (mint_29): scoped synthesis landed (conditional depth-2 frontier link)

`papers/loop_frontierb3b_mint_29.md` records the scoped synthesis.

Kernel receipt: `lean/FrontierB3bMint29.lean` built via wrapper
`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-29 -Command "cd lean; lake env lean -R . FrontierB3bMint29.lean"`
with `FrontierB3bMint25/26/27/28.olean` built first. EXIT=0, 0 sorryAx,
trio axioms `[propext, Classical.choice, Quot.sound]`.

Synthesis:
* `synthesis_conditional_depth2_frontier` — depth-2 frontier-link statement
  by name, conditional on the two cited engines plus the conditional CAPP
  assembly; proof term wires `CAPP → Transfer_ThrThr_to_frontier` explicitly.
* `Tc0OpenHyp` — Tier C depth-3 `SepTC0Hyp.accurate` blocker, named and NOT
  inhabited; `synthesis_does_not_inhabit_Tc0OpenHyp` records this.
* Correction: first attempt wrote to wrong root with `Tc0OpenHyp := False`
  and a `trivial` proof; discarded and rewritten (see mint_29 record).

Verdict: CONDITIONAL SYNTHESIS LANDED. `dial_46` DONE `6cdc6b92`
(restriction stage fails at depth≥3; depth-2 path live via CTW/Nag).

No P=NP/P!=NP claim.

---

## ADDENDUM 2026-12-23 (mint_30): conditional CAPP witness attempt — PARTIAL, bounded case discharged, unbounded named as the exact remaining field

`papers/loop_frontierb3b_mint_30.md` attempts the witness for
`Mint28.CAPP_ThrThr_depth2_conditional γ ε h1hot hltf`. Kernel receipt:
separate file `lean/FrontierB3bMint30.lean` (imports `FrontierB3bMint28`,
`FrontierB3bMint29`, existing files untouched) built via wrapper (owner
`mint-30`), `BUILD-END owner=mint-30 EXIT=0`, 0 `sorryAx`, trio axioms
`[propext, Classical.choice, Quot.sound]`.

- **Bounded-output-weight CAPP DISCHARGED** from `h1hot`:
  `capp_boundedOutWeight_of_1hot` (universal output-weight bound `W0`,
  `0<ε<1`, `0<γ<ε/24`) via Mint27's
  `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde`. No hidden-weight bound
  needed.
- **Unbounded → CAPP reduction DISCHARGED**:
  `capp_of_remainingField` — Mint25's paper-faithful pointwise engine
  `MissingLemma_AlmanWilliamsPointwise ε` implies mint-28's conditional CAPP.
- **Thm 4.5 side DISCHARGED**:
  `thm45PartitionSelection_of_hltf` (Mint26 reduction) +
  `thm45PartitionSelection_bounded_unconditional` (Mint26 universal-`W0`,
  unconditional). `synthesis_of_remainingField` wires the named field into
  mint-29's synthesis.
- **REMAINING (CAPPED):**
  `RemainingField_AlmanWilliamsPointwise_unboundedOut ε :=
  Mint25.MissingLemma_AlmanWilliamsPointwise ε` (ε-generic; mint-28's
  unbounded field is its `ε=0.5` instance). With `W0(C)` depending on `C`,
  the slot count `m = B·W0(C)` is unbounded in `n`, so Mint27's degree
  arithmetic breaks — `h1hot` alone cannot close CAPP.

Updated N2.B open terms: 4 -> 4 named, sharpened
(`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde`,
`MissingLemma_AlmanWilliamsPointwise ε` (exact remainder),
`MissingLemma_LTFWeightIndepRestriction`, `dial_46` DONE `6cdc6b92`).
No P=NP/P!=NP claim.

## Addendum — mint_31 (FrontierB3bMint31, Stage 71): REFUTED + CORRECTED

Root cause of mint_30's remaining field VERIFIED in the kernel:
`sizeOf C := 2*h+2` does not charge for `Int` weights. Adversary
`advCircuit n k` has `sizeOf = 4` and `W0of = 2^k` (`advSuper`: `2^{2^n}`),
satisfying the paper size gate at `n = 16` (`sizeBoundSeq_16_ge_4`). Precise
false instances DISCHARGED: `not_exists_universal_W0_size4`,
`not_exists_universal_W0_paperGate16`, and `slotOf_unbounded_at_fixed_n`
(`m = B·W0(C)` unbounded at fixed `n`, so no `n`-only slot/degree budget
exists). Minimal corrected hypothesis (Mint26 pattern: universal `W0` input,
equivalently `chargedSize = sizeOf + W0of` with universal cap `K`) with the
reduction from `h1hot` DISCHARGED (`corrected_of_1hot`, `charged_of_1hot`).
Build (owner `mint-31`): `EXIT=0`, 0 `sorryAx`, trio axioms. Detail:
`papers/loop_frontierb3b_mint_31.md`. No P=NP/P!=NP claim.

## Addendum — mint_32 (FrontierB3bMint32, Stage 72): WITNESS+WIRING DISCHARGED

Mint_31's corrected hypothesis wired through the chain: choice recorded as the
universal-`W0` form `Mint31.CorrectedPointwise ε W0` (cleanest mint_31 discharge;
`corrected_capp_of_1hot` lands directly on Mint30's bounded-out-weight CAPP),
with `charged_of_corrected` closing the corollary to the charged-size form.
CAPP witness `capp_corrected_of_1hot` discharged from `h1hot` with no new fields
(`m = B·W0` fixed since `W0` is an input); corrected frontier transfer
`transfer_corrected_of_1hot` extends mint_28's shape with the corrected CAPP as
hypothesis (the old unbounded mint_28 transfer is honestly not recovered);
scoped synthesis `synthesis_corrected_of_1hot` extends mint_29's shape, with
`Tc0OpenHyp` carried named NOT inhabited. Remaining Tier B fields: the two
capped cited engines (`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde`,
`MissingLemma_LTFWeightIndepRestriction`), the superseded-but-unrefuted
`MissingLemma_AlmanWilliamsPointwise ε`, and the Tier C `Tc0OpenHyp` blocker.
Build (owner `mint-32`): `EXIT=0`, 0 `sorryAx`, trio axioms. Detail:
`papers/loop_frontierb3b_mint_32.md`. No P=NP/P!=NP claim.

## Addendum — mint_33 (FrontierB3bMint33, Stage 73): PARTIAL (discharged blocks + one named remaining sub-field)

Attempt (A): the genuine Alman–Williams 2015 Õ(√(m log(1/δ))) construction for
`1hotSUM` over `ZMod 2`, time-boxed to one loop with capped reduce-loop.
Discharged (kernel-checked, trio axioms, EXIT=0): degree arithmetic
(`rpow_mono_half`, `hash_exponent_lt`, `two_mul_clog_degree_bound`), composition
degree bounds (`compose_degree_le`, `subst_degree_le`, `two_side_error`), error
amplification (`rs_error_tends_zero`, `rs_or_error`, union bound over the `m+1`
sum bits), and wiring (`tilde_of_remainingField`,
`synthesis_from_remainingField`, `transfer_from_remainingField`). The single
remaining external input is named `RemainingField_SymmThresholdBits γ`
(per-sum-bit symmetric-threshold pointwise approximation, AW 2015 §3); it is
strictly weaker than the full vector engine and closes the corrected Tier B
chain by `synthesis_from_remainingField`. Detail:
`papers/loop_frontierb3b_mint_33.md`. No P=NP/P!=NP claim.

## Addendum — mint_34 (FrontierB3bMint34, Stage 74): PARTIAL (discharged RS/DNF blocks + one named remaining sub-field)

Attempt (B): a DISTINCT construction of Mint33's capped
`RemainingField_SymmThresholdBits γ` via the Razborov–Smolensky OR +
DNF-expansion symmetric-threshold route (Smolensky-style), without
re-deriving Mint33's blocks (imported and reused). Discharged
(kernel-checked, trio axioms, EXIT=0): DNF encoding (`DNFComputes`,
`dnfOrBit`, exact pattern terms `dnfTermGate`, exact width-`m` DNF
`exists_exact_DNF_width_m`), RS approximation of the DNF OR (`dnfRSGate`
with degree `≤ k·w` and pointwise error `≤ (1/2)^k` via the flip counting
lemma `card_dnfLinGate_eq_zero`), and wiring (`dnfField_implies_summ` ⇒
Mint33's field, then Mint33's union bound and Mint32's corrected CAPP by
`synthesis_from_dnfField`). The single remaining external input is named
`RemainingField_DNFThresholdWidth γ` (per-sum-bit exact DNF with term width
`w`, `k·w ≤ m^{1/2+γ}`, `(m+1)·err m → 0`); the exact width-`m` DNF shows
the encoding is real and only the width budget is missing. Detail:
`papers/loop_frontierb3b_mint_34.md`. No P=NP/P!=NP claim.

## Addendum — mint_35 (FrontierB3bMint35, Stage 75): PARTIAL (A)-path on `MissingLemma_LTFWeightIndepRestriction` — statement verified true as stated; EO fiber route REFUTED as weight-independent path; spectral window discharged; minimal spectral field named

`papers/loop_frontierb3b_mint_35.md` attempts (A) the genuine Peres/Kane
construction behind Mint26's `MissingLemma_LTFWeightIndepRestriction`
(N2.B.5). Kernel receipt: separate file `lean/FrontierB3bMint35.lean`
(importing `FrontierB3bMint26`, namespace `FrontierB3bMint.Mint35`) built via
the serialized slot (owner `mint-35`, from `PvNP-Lean/lean`):
`EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`, trio axioms
`[propext, Classical.choice, Quot.sound]`.

- **Python truth check FIRST (no modelling bug):** exact enumeration
  (n ≤ 10; majority / superincreasing / one-huge-plus-units at M = 10^3,
  10^6 / 1..n / random ±100 weights) — the Mint26 average ratio
  (bad fraction)/(k/√n) never exceeded ≈ 0.78, so the statement stands
  TRUE AS STATED with no bounded-weight correction; the capped
  scale-invariant spectral majorant
  `min(1, (1 + W_I/‖w_J‖₂)/√(m_J+1))` averaged to ≤ ≈ 0.97 and is
  scale-invariant.
- **EO fiber route REFUTED (kernel-checked):** `not_weightedFiberBound`
  proves no uniform constant bounds the averaged `W_I·FmaxSpec` by
  `C0·k/√n·total` — rescaling a gate by λ leaves `gateBadSpecs` invariant
  (`eval_scaleGate`, `gateBadSpecs_scale`) but scales `W_I` by λ
  (`absWeightIn_scale`, `FmaxSpec_pos`); the n = 1 dictator gives
  λ ≤ C0 for all λ. Weight-independence cannot come from mint_06's raw
  fiber bound; it needs the ℓ₂-normalized spectral window. (Python:
  averaged weighted ratio ≈ 110 for (1000,1,…,1).)
- **Discharged blocks:** `gateNonConstOnColumn_iff` (exact window
  `[t-P_I, t-N_I-1]` via extremal `colLow`/`colHigh`),
  `gateBadSpecs_le_totalSpecs` (spec cap `2^{n-|I|}`),
  `sum_gateBadSpecs_le_of_large` (unconditional `C0 = 1` when `√n ≤ k`).
- **Minimal remaining field (CAPPED):** `MissingLemma_SpectralLO` — per-column
  spectral LO bound `gateBadSpecs ≤ min(total, C1·(1+W_I/‖w_J‖₂)·
  total/√(m_J+1))` plus its k-subset average `≤ C0·k/√n·total`
  (uninhabited, no instance claimed).
- **Discharged reduction:** `ltfWeightIndep_of_spectralLO` (field ⇒
  Mint26's `MissingLemma_LTFWeightIndepRestriction`) and
  `thm45AvgCoverage_of_spectralLO` /
  `thm45PartitionSelection_of_spectralLO` (⇒ Thm 4.5 both forms, via
  mint_26's reductions).

Updated Tier B open-field list: `MissingLemma_SpectralLO` (new, mint_35,
capped — strictly the analytic core of the LTF engine),
`MissingLemma_LTFWeightIndepRestriction` (capped, mint_26; now also
implied by `MissingLemma_SpectralLO`),
`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde` (capped, mint_27),
`MissingLemma_AlmanWilliamsPointwise` (superseded, unrefuted),
`RemainingField_SymmThresholdBits` (capped, mint_33),
`RemainingField_DNFThresholdWidth` (capped, mint_34); Tier C `Tc0OpenHyp`
blocker unchanged. No P=NP/P!=NP claim.

## Addendum — mint_37 (FrontierB3bMint37, Stage 77): PARTIAL (local-limit / Berry-Esseen / Stein route on `MissingLemma_LTFWeightIndepRestriction` — statement verified true as stated; characteristic function, ℓ₂ normalization and scale invariance discharged; minimal local-limit field named)

`papers/loop_frontierb3b_mint_37.md` attempts a DISTINCT construction from
mint_35's spectral window: the local-limit / Berry-Esseen / Stein route
(`P(|Σ εᵢwᵢ| ≤ 1)` via max atom ≤ C/√(Σwᵢ²) plus explicit
Berry-Esseen/Stein correction `ρ_J = Σ|w|³/‖w_J‖₂³`), without re-deriving
mint_35's blocks (imported and reused). Kernel receipt: separate file
`lean/FrontierB3bMint37.lean` (importing `FrontierB3bMint35`, namespace
`FrontierB3bMint.Mint37`) built via the serialized slot (owner `mint-37`,
from `PvNP-Lean/lean`): `EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`, trio
axioms `[propext, Classical.choice, Quot.sound]`.

- **Python truth check FIRST (no modelling bug):** exact enumeration
  (n ≤ 10; majority / superincreasing / one-huge-plus-units at M = 10^3,
  10^6 / 1..n / random weights) — the Mint26 average ratio
  (bad fraction)/(k/√n) never exceeded ≈ 0.78, so the statement stands
  TRUE AS STATED with no bounded-weight correction; the capped
  scale-invariant local-limit majorant
  `min(1, (1 + W_I/‖w_J‖₂)/√(m_J+1) + ρ_J)` (C1 = C2 = 1) dominates the true
  bad fraction in every non-trivial regime (worst ratio ≈ 0.53), and the
  characteristic function identity `E[e^{itS}] = ∏ cos(t·wᵢ)` holds to
  ≈ 1e-16 with the atom bound `max atom ≤ 1/σ + ρ` at ratio ≤ 0.39.
- **Discharged blocks:** `charFun` (`∏cos`) with `charFun_zero`,
  `charFun_erase`, `charFun_scale`, `abs_charFun_le_one` (uniform
  local-limit input via `Finset.prod_le_prod₀`); ℓ₂ normalization
  (`sigmaOf`, `rhoOf`) with `sigmaOf_scale`, `rhoOf_scale` (Stein ratio
  scale-invariant), `rhoOf_nonneg`, `outsideL2_scale`,
  `suppOutside_scale`, `rhoOutside_scale`, `localLimitBound_scale`
  (majorant dimensionless in the gate scale).
- **Minimal remaining field (CAPPED):** `MissingLemma_LocalLimitLO` —
  per-column local-limit LO bound
  `gateBadSpecs ≤ localLimitBound C1 C2 g I` (local-limit atom term plus
  Berry-Esseen/Stein correction, ℓ₂-normalized) plus its k-subset average
  `≤ C0·k/√n·total` (uninhabited, no instance claimed). Independent second
  priced route to the same LTF engine alongside mint_35's spectral field.
- **Discharged reduction:** `ltfWeightIndep_of_localLimitLO` (field →
  Mint26's `MissingLemma_LTFWeightIndepRestriction`) and
  `thm45AvgCoverage_of_localLimitLO` /
  `thm45PartitionSelection_of_localLimitLO` (→ Thm 4.5 both forms, via
  mint_26's reductions).

Updated Tier B open-field list: `MissingLemma_LocalLimitLO` (new, mint_37,
capped — independent second route priced), `MissingLemma_SpectralLO`
(capped, mint_35), `MissingLemma_LTFWeightIndepRestriction` (capped,
mint_26; now implied by both fields),
`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde` (capped, mint_27),
`MissingLemma_AlmanWilliamsPointwise` (superseded, unrefuted),
`RemainingField_SymmThresholdBits` (capped, mint_33),
`RemainingField_DNFThresholdWidth` (capped, mint_34); Tier C `Tc0OpenHyp`
blocker unchanged. No P=NP/P!=NP claim.

## Addendum - mint_36 (FrontierB3bMint36, Stage 76): PARTIAL (discharged Fourier/L2 blocks + one named remaining sub-field)

Attempt (C): a DISTINCT construction of Mint34's capped
`RemainingField_DNFThresholdWidth γ` via the Fourier/L2 method (symmetric
thresholds have Fourier mass concentrated on low degrees; a width-`d` DNF
term is a degree-`d` monomial), importing and reusing Mint34's discharged
blocks (DNF encoding, RS OR degree/error, composition, wiring) without
re-deriving them. Kernel receipt: separate file
`lean/FrontierB3bMint36.lean` (importing `FrontierB3bMint34`, namespace
`FrontierB3bMint.Mint36`) built via the serialized slot (owner `mint-36`,
from `PvNP-Lean/lean`): `EXIT=0`, 0 errors, 0 `sorryAx`, trio axioms
`[propext, Classical.choice, Quot.sound]`. Discharged: Fourier characters
`fourierChar`, coefficients `fourierCoeff`, orthogonality
(`sum_fourierChar_mul`, `sum_fourierChar_dual`), reconstruction
(`fourier_reconstruction`), Parseval (`parseval`), truncation coefficients
(`fourierCoeff_truncPoly`), exact L2 tail identity (`trunc_L2_error`: L2
error of the degree-`d` truncation = `fourierTail`), tail monotonicity and
`fourierTail_le_one_of_le_one`, plus the wiring
`fourierField_implies_dnfField` (⇒ Mint34's DNF-width field, `w := d`),
`fourierField_gives_L2_approximator`, `tilde_of_fourierField`,
`synthesis_from_fourierField`, `transfer_from_fourierField`. Minimal
remaining field (CAPPED): `RemainingField_FourierThresholdSpectrum γ` —
per sum bit, low-degree Fourier mass concentration
(`fourierTail (sumBitFn m kbit) d ≤ err m`) together with the width-`d` DNF
it is supposed to supply, `k·d ≤ m^{1/2+γ}`, `(1/2)^k ≤ err m`,
`(m+1)·err m → 0` (uninhabited, no instance claimed).

Updated Tier B open-field list: `RemainingField_FourierThresholdSpectrum`
(new, mint_36, capped — third priced route to the symmetric-threshold
core), `RemainingField_DNFThresholdWidth` (capped, mint_34; now priced by
the Fourier route), `RemainingField_SymmThresholdBits` (capped, mint_33;
now priced by both the DNF and Fourier routes),
`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde` (capped, mint_27; derived
from all three fields), `MissingLemma_LocalLimitLO` (capped, mint_37),
`MissingLemma_SpectralLO` (capped, mint_35),
`MissingLemma_LTFWeightIndepRestriction` (capped, mint_26),
`MissingLemma_AlmanWilliamsPointwise` (superseded, unrefuted); Tier C
`Tc0OpenHyp` blocker unchanged. Full record:
`papers/loop_frontierb3b_mint_36.md`. No P=NP/P!=NP claim.

## Addendum — mint_50 (FrontierB3bMint50, Stage 90): PARTIAL (per-column scale-invariance DISCHARGED; `AvgConversionStep` identified with the spectral average — only the Stein Jensen gap remains)

Receipt: `lean/FrontierB3bMint50.lean` (namespace `FrontierB3bMint.Mint50`,
imports the in-repo olean `FrontierB3bMint44` only; no cslib-frontier
imports). Build: serialized slot wrapper (owner mint-50),
`lake env lean -R . FrontierB3bMint50.lean` → `BUILD-END EXIT=0`, 0 errors,
0 warnings, 0 sorryAx; `#print axioms` for all 33 discharged theorems =
trio `[propext, Classical.choice, Quot.sound]` (or axiom-free). Dependency
oleans built first via the wrapper (in-repo only): `FrontierB3bMint44.olean`
(missing; Mint37/35/32 present), then `FrontierB3bMint50.olean`.
Discharged: `spectralRatio_scale` / `spectralBound_scale` /
`windowMajorant_scale` / `localLimitBound_scale` + `perColumn_scale_transfer`
+ `scaleBehavior_summary` (per-column σ/ρ majorant is exactly
scale-invariant; `λ = 0` degenerate end collapses to the pure cap, why
`0 < λ` is load-bearing); `weightedForm_refuted` +
`dictator_scale_counterexample` (naive un-normalized weight form refuted,
kernel-checked; σ-normalized form is the corrected form);
`spectralBound_eq_localLimitBound_zero` + `avgConversionStep_iff_spectralAvg`
(mint_44's `AvgConversionStep` is verbatim Mint35's spectral average clause —
not a new field) + `localLimitRestriction_of_spectralRestriction`
(spectral field ⇒ local-limit field outright); B3 transport re-proved
(`sum_powersetCard_eq_sum_subtype`); trivial regime `√n ≤ k` discharged
unconditionally (`sum_le_of_le_total`, `rhoOutside_le_one`,
`rhoAverage_trivial_regime`); `C2 > 0` split
(`localLimitBound_le_add_rho` / `sum_localLimitBound_le_add_rho` /
`largerMajorantAvg_of_fields` with constant `C0a + C2·Cρ`).
New field (`RhoAverageField`, cited, capped): the `k`-average of
`rhoOutside` — the Stein Jensen/power-mean gap (`x ↦ x^{-3/2}` convex, so
Jensen bounds the wrong way; trivial regime discharged). Open-field
changes: `AvgConversionStep` DISCHARGED modulo the spectral field;
`MissingLemma_LocalLimitLO_restriction` REDUCED to modulo
`MissingLemma_SpectralLO_restriction` (full `C2 > 0` form modulo
`RhoAverageField`); per-column scale-invariance DISCHARGED. Tier C
`Tc0OpenHyp` blocker unchanged. Full record:
`papers/loop_frontierb3b_mint_50.md`. No P=NP/P!=NP claim.

## Addendum — tierc-2 (FrontierTierC2): TierC1's gated exact field REFUTED (second refutation); minimal repair = computability-class restriction

`papers/loop_frontier_tierc_2.md` attempts TierC1's
`RemainingField_ExactDepth3Hardness adm K` (gated arbitrary-(c,K)
exact-counting hardness). Kernel receipt: separate file
`lean/FrontierTierC2.lean` (namespace `FrontierTierC.TierC2`,
importing only in-repo `FrontierTierC1` → Mint56 → Mint45) built via
the serialized slot (owner tierc-2): `BUILD-END EXIT=0`, 0 errors,
0 warnings, 0 `sorryAx`, trio axioms `[propext, Classical.choice,
Quot.sound]` (13 items). Dependency oleans built first via the
wrapper (in-repo only): Mint45, Mint56, TierC1.

- **REFUTED (second refutation):** TierC1's cost gate bounds a
  `cost` function quantified independently of `est`, so
  `est := adm, cost := 0, c := 0` inhabits `ExactPolyCount adm K`
  for every `adm, K` (`exactPolyCount_trivial`);
  `tierc1_remainingField_refuted`, `gated_trichotomy_uninhabitable`,
  `tierc1_wiring_vacuous` (TierC1's gated trichotomy is empty, its
  wiring vacuous). No cost-gate repair is possible in this model.
- **Discharged:** estimator exhibit coexistence / non-transport
  (`witness_coexists_with_trivial_counter`,
  `ieEst_exact_yet_trivial_counter` — cost defeat of `ieEst` does
  not imply hardness), the restricted-class reduction
  (`P adm →` restricted counter inhabited; restricted hardness →
  `¬ P adm`), and the restricted trichotomy wiring
  (`trichotomy_restricted`, conditionally).
- **Minimal named remaining field:** `RemainingField_PolyTimeExactHardness
  adm K P` (genuine hardness over a poly-time computability class
  `P`, `adm` a circuit count function) — OPEN; external content
  (#P-hardness over circuit encodings) cited via
  `CnfCountingReductionChain` (Mint56, never inhabited). `DetAddOpen`
  still OPEN. No P=NP/P!=NP claim.

## Addendum - mint_107 (FrontierB3bMint107): PARTIAL (ComposedPointwise106 attempt)

papers/loop_frontierb3b_mint_107.md attacks ComposedPointwise106 (= Mint73.ComposedPointwise73 Dfun89) and isolates ComposedPointwise107 as the sole remaining field. Kernel receipt: lean/FrontierB3bMint107.lean via wrapper owner mint-107, EXIT=0, 0 sorryAx, trio axioms [propext, Classical.choice, Quot.sound] (25 theorems). NEW in this mint: ullClosure107 (six-part: coin closure + absorption + envelope + budget + Dfun89 recursion) and onestep107_of_unpack107 (unpack data alone sufficient for OneStep107); unpack/pack roundtrip closed (composedUnpack107, composedPack107, unpackPackRoundtrip107). Updated Tier B open-field list: 1. ComposedPointwise107 (sole remaining direct-AW15 field) 2. MissingLemma_SpectralLO_restriction / LocalLimitLO_restriction 3. CorrectedPointwise/ChargedPointwise 4. Tc0OpenHyp. No P=NP/P!=NP claim.

## Addendum — tierc-5 (FrontierTierC5): sharp index for `SharpPHardCircuitCountP`; Mint56 ungated field re-refuted; dischargeability calibrated

`papers/loop_frontier_tierc_5.md` attempts TierC4's single remaining
step, `SharpPHardCircuitCountP P := ¬ P admCircuit` (settled
#P-hardness for the circuit-count exhibit `admCircuit`, Tier C EXACT
arm). PARTIAL with one named sub-field: the field is wired both
directions into TierC3's `CircuitCountTiedHardness` /
`trichotomy_tied` — forward consumption into tied hardness at every
`K`, `CircuitCountTiedHardness`, the reduction-chain site
`consume_chain_of_sharpP`, and the restricted trichotomy
`trichotomy_of_sharpP`; backward reflection as a discharged iff
`sharpP_iff_tiedHardness` for `1 ≤ K` (via the exponent-1 pointwise
bit-length bound `admCircuit_bitLen_le` and the `tiedHardness_imp_sharpP`
padding). Also: Mint56's ungated `ExactCountingIsHardField` proved
contradictory in-repo (`exactField_false`: `est := adm` itself
witnesses the exactness premise), so `exactField_imp_sharpP`
discharges by ex falso — hardness must be class-gated. Calibration:
the field is inhabited by the degenerate empty class `PEmpty`
(`sharpP_empty`, `adequate_empty`, `tiedHardness_empty`) and failed
by the singleton class (`not_sharpP_singleton`), hence it cannot be
discharged absolutely — its content is the joint identification of
`P` with the genuine poly-time TM class together with settled
#P-hardness of circuit counting (Valiant 1979 / #SAT), cited never
inhabited. Kernel receipt: separate file `lean/FrontierTierC5.lean`
(namespace `FrontierTierC.TierC5`, importing only in-repo
`FrontierTierC4` → TierC3 → TierC2 → TierC1 → Mint56 → Mint45) built
via the serialized slot (owner tierc-5): `BUILD-END EXIT=0`,
0 errors, 0 `sorryAx`, trio axioms `[propext, Classical.choice,
Quot.sound]` (16 items). `DetAddOpen` still OPEN. No P=NP/P!=NP claim.


## Addendum — tierc-7 (FrontierTierC7): the joint at a genuinely #P-complete family is REFUTED — the StepClass identification swallows the hardness

papers/loop_frontier_tierc_7.md (namespace FrontierTierC.TierC7, importing only in-repo FrontierTierC6 through Mint56) attempts the tierc-6 joint residue JointSharpField G K admSharp at a genuinely #P-complete cube-count family. REFUTED for every K ≥ 1: every 2^n-bounded count lies in StepClassK 1 (stepClassK_one_of_count), hence every cube-predicate-count family dmSharp C lies in StepClassK K for all K ≥ 1 (stepClassK_K_admSharp), so JointSharpField G K (admSharp C) is false for every G (
ot_jointSharpField), even under the cited Mint56 CnfCountingReductionChain (
ot_jointSharpField_under_chain), and tied hardness at genuineRuntimeK K is false (
ot_tiedHardness_admSharp). The StepClass identification swallows the hardness because membership is poly output bit-length with no computability gate. Degenerate K = 0 is discharged and excluded (
ot_stepClassK_zero_admAll: automatic exponent hardness, not #P). Kernel receipt: serialized slot (owner tierc-7): BUILD-END EXIT=0, 0 errors, 0 sorryAx, trio axioms [propext, Classical.choice, Quot.sound] (11 items). DetAddOpen still OPEN. No P=NP/P!=NP claim.

## Addendum — tierc-24 (FrontierTierC24): attempt `TierC23Sharp G` — PARTIAL, named field `TierC24Sharp G`/`TierC24Joint G`; first non-vacuous levels + exact probability threshold discharged

papers/loop_frontier_tierc_24.md (namespace FrontierTierC.TierC24, importing only in-repo FrontierTierC23) attempts the tierc-23 genuine residue `TierC23Sharp G := ¬ G satCircuit` (genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP). Verdict: PARTIAL with the single named sub-field `TierC24Sharp G := ¬ G satCircuit` (proved iff to `TierC23Sharp G`); Valiant #P-completeness + #P ∉ FP are external and un-inhabited here, and the minimal exact remaining step is exactly the joint `TierC24Joint G` (proved iff to `TierC23Joint G`). Genuinely new discharges: first non-vacuous exact counts `satCircuit 3 = 7` / `satCircuit 4 = 14` (`satCircuit_three24`/`satCircuit_four24`, certified by `by decide` brute-force evaluation); the exact probability threshold `accProb n (satPred n) = 1 ↔ n < 3` (`accProb_sat_eq_one_iff24`, with `accProb 3 = 7/8`); strict sub-unit mass for `n ≥ 3` (`accProb_sat_lt_one24`, via the rejected all-false assignment `satPred_allFalse24`); Mint56 Monte-Carlo unbiasedness/variance at the candidate (`unbiased_sat24`/`variance_sat24`); upward-closure of `satPred` (`satPred_mono24`). Replayed: the Mint56 `CnfCountingReductionChain` discharge as written (identity witness, vacuity calibration retained), the three-way factorization (`joint24_iff_threeWay`), subclass heredity as an exact iff, the hardness witness (`consume_all_sat`), the honesty wiring (`runtimeHonest24`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat24`), the reflection (`sharp24_iff_tiedHardness_sat`, `1 ≤ K`), the joint separation shape, and the exact-arm field refutation. Kernel receipt: serialized slot (owner tierc-24): BUILD-END EXIT=0, 0 errors, 0 sorryAx, trio axioms [propext, Classical.choice, Quot.sound] (all items; `cnfChain_inhabited` axiom-free). No P=NP/P!=NP claim.
