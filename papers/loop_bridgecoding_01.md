# Loop bridgecoding_01: B0 coding (Nat + primrec eval code) and B1 grounding attempt against real cslib-frontier endpoints

DECIDES: per fragment of BridgeInst `Circ` (oracle-free, oracle,
run-steps, size, consumed), whether B0 coding and B1 tmCost grounding
(`GAP_CIRCUIT_TM_GROUNDING`) are discharged, false, or still open.
HOURS: one coding pass plus one clone verification pass.
PRIOR CASE: loop_bridgeinst_01/_02 (BridgeInstShadow Circ/evalC,
bridgeBeta, QbBridge), loop_bridgetransfer_01/_02 (BridgeData B0/B1
fields, b1_size/consumed_grounded, b1_steps_not_frozen),
loop_williams_sources_01 (WilliamsSourceNotes skeleton, cslib
endpoint audit at scoped snapshot).
ANALOGUE: SlotIIAtom section 28 (`tm2_execute_translateCodeExt`)
and section 11 embed (`OCode.embed`, `embed_evalnQ_fst_eq_evaln`)
patterns, replayed/companioned here; sister theorems cited by name.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
STOC 2026 and cslib-frontier theorems are external conditional
inputs only; none is proved or re-proved here.

QUESTION (effect terms): can BridgeInst `Circ` be coded (B0) so that
its evaluation is computable through the OCode/code stack of
SlotIIAtom, and does that coding discharge the B1 tmCost grounding
field (`oracleCostBridge O A = tmCost O' (beta (encode A)) ...`) for
the frozen consumed beta, in whole or per fragment?

DOMAIN CENSUS (actors: Circ constructors constF/constT/input/
oracleLeaf/notC/andC/orC/oracleOf/iteC, assignment code, Nat oracle
code, evalC accounting (value, queries, steps), beta candidates
(consumed bridgeBeta, size circSize, run-steps); currencies bits =
beta coordinate, actions = queries):

- BridgeInstShadow (read in full here): Circ/evalC replayed in
  BridgeCodingShadow section 1 (attribution there). bridgeBeta =
  empty-oracle steps; oracleCostBridge = (bridgeBeta, queries);
  branchCirc empty (false, 1, 3), true-oracle (true, 6, 7).
- SlotIIAtom (imported): OCode/OEvalnQ/tmCost (section 11),
  embed_evalnQ_fst_eq_evaln (section 11 transfer), tmCost_mem/
  tmCost_zero/tmCost_guard, tm2_execute_translateCodeExt
  (section 28, Nat.Partrec.Code to TM2).
- BridgeTransferShadow (read; BridgeData not imported, sister file
  read-only): B0 encode/decode fields, B1 tm_grounded form,
  b1_size_grounded / b1_consumed_grounded (rfl frozen shapes) and
  b1_steps_not_frozen (branchCirc 3 vs 7) over replayed CircApp.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the replayed Circ/evalC as the
improved instrument (same accounting as BridgeInst, costs still
returned numerically). Fig 8 :40-42 separates the B1 failures: the
oracle-fragment tmCost mismatch is a fact about this coding route
(the term, a query-counting OCode coding, was not found and not
proved impossible), while run-steps non-frozenness is proved
unattainable in frozen form at any beta. Fig 5 :65-66 licenses the
B0 coding and evalNum as ordinary bound terms (encode/decode/evalNum
written down, retraction and correctness accrued as kernel
theorems), and the STOC skeleton fields as named hypothesis terms
bound before any use.

## STEP 0: clone and endpoint verification (WORLD, actually opened)

Clone: `git clone --depth 1 https://github.com/cslib-community/cslib-frontier`
into `C:\Users\Admin\Desktop\decode\cslib-frontier-latest` (outside
the PvNP-Lean repo; read-only reference; not committed, verified by
git status at commit time). Shallow HEAD commit:
`4e3058677529fddd9cbef66184387b976c00e4b0`.

Endpoint inventory at that commit (each line read in the clone;
PR #15860 is the locator supplied in the spawn prompt and in
loop_williams_sources_01; the theorem statements below were verified
by reading the clone files, not by citing the PR page):

| Endpoint | Clone location | Statement (short form) | Status |
|---|---|---|---|
| `not_forall_NQuasiP_quasiPoly_ACC0Thr` | `CslibFrontier/Computability/Circuit/Boolean/SymAnd/ACC0/NQuasiPNotACC0Thr.lean:177` | forall kappa, not (every L in NQuasiP encBits has m d c and RealAccThrCircuit n 1 of topDepth <= d, size <= 2^(c*(log2 n + 1)^kappa) at every n). Doc at :166-176 cites MurrayWilliams2018 Theorem 1.3. | FOUND |
| `not_forall_NQuasiP_mem_ACC0Thr` | same file :203 | `not_forall_NQuasiP_mem_ACC0Thr : not (forall L in NQuasiP encBits, L in ACC0Thr)`, kappa = 1 case against `Cslib.Circuits.Boolean.ACC0Thr`. | FOUND |
| `exists_accThrSAT_decider` | `.../SymAnd/ACC0/ThrSAT.lean:761` | exists eps delta c0 positive, eps < delta < 1, and a decider with ComputableInOWithOutput and time bound `M * 2^(n - c0 * n^delta) + M` on shallow encodings. Decision (SAT) form. | FOUND |
| counting (#SAT) form | same file :755-758 | "Williams2014Thr, Theorem 1.2 proves the stronger counting (`#SAT`) theorem via 2l symmetric Bit_i circuits, which remains open; this theorem proves the decision (`SAT`) form" (doc comment at :755). | OPEN per upstream doc |
| `exists_hard_formula_deMorgan_of_accThrSAT` | `.../SymAnd/ACC0/ThrWitnessVerifier.lean:1296` | parametric: fast ACC0[m]-THR SAT (HasFastAccThrSAT m (d+3)) plus quasipolynomial RealAccThrCircuit evaluation of circuitEvalLanguage gives H in NTIME 2^n and a hard De Morgan formula property. | FOUND |
| `ACC0Thr` | `.../Boolean/ACC0/ThresholdClass.lean:190` | `def ACC0Thr : Set (Language Bool) := union over m >= 2 of AC0ModThr m`. | FOUND |
| `QuasiACC0Thr` | same file :208 | `def QuasiACC0Thr := union over m >= 2 of QuasiAC0ModThr m`. | FOUND |
| `RealAccThrCircuit.exists_deMorgan_simulation` | `.../Boolean/ACC0/Threshold.lean:819` | De Morgan fan-in-two simulation, size and depth bounds as stated at :819-829 (AccThrCircuit version at :782). | FOUND |
| `computableInO_symAndThrCountList` | `.../SymAnd/ACC0/ThrEval.lean:65` | `exists c, ComputableInOWithOutput SymAndThrInstance.countList encSymAndThrInstance (encList encNat) (symAndThrEvalTime c) (symAndThrEvalTime c)`. | FOUND |
| `symAndThrEvalTime` | `.../SymAnd/ACC0/ThrEval/Spec.lean:219` | `@[expose] def symAndThrEvalTime (c : Nat) (x : SymAndThrInstance) : Nat` (grep-located, line read by search). | FOUND |

Murray-Williams decision-SAT ingredient chain as landed upstream:
`exists_accThrSAT_decider` (ThrSAT) feeds
`exists_hard_formula_deMorgan_of_accThrSAT` (ThrWitnessVerifier),
which feeds both `not_forall_NQuasiP_*_ACC0Thr` endpoints
(NQuasiPNotACC0Thr :185-187, :193 use exactly those two). Counting
#SAT remains open upstream (ThrSAT :755-758 quote above). These are
cited as external conditional inputs only; none is imported (the
clone is not a lake dependency of PvNP-Lean) and none is used in any
proof in BridgeCodingShadow.lean.

Route (b) incompatibility note (why route (a) was taken): the
upstream circuit types (`RealAccThrCircuit` :416 in
ACC0/Threshold.lean, `AccThrCircuit`) are straight-line
`Circuit signature n m` objects with bottom LTF gates and a MOD_top;
they have no oracle-query gate (`oracleLeaf`/`oracleOf` with
per-evaluation query counting) and no lazy branch gate (`iteC`
evaluating only the taken branch). Embedding BridgeInst Circ into
that fragment would therefore cover at most the oracle-free,
non-lazy fragment, and would require replaying substantial upstream
definitions. Route (a) was chosen instead; the oracle and lazy
fragments stay BridgeInst-local throughout (sections 2-5).

## STOC 2026 primary text: attempted opening, NOT verified in-room

- ACM landing page `https://dl.acm.org/doi/10.1145/3798129.3800802`
  and PDF `https://dl.acm.org/doi/pdf/10.1145/3798129.3800802`:
  both fetches failed in-room ("Unable to fetch"). No theorem text
  was obtained from ACM.
- ECCC TR26-039 page `https://eccc.weizmann.ac.il/report/2026/039/`:
  opened, returned the maintenance page. Verbatim opening text:
  "Our website is temporarily unavailable" and "We are in the
  process of updating our web servers. This can take several
  hours." No paper text obtained.
- Web search (secondary) confirmed the listing exists: title
  "Superquadratic Lower Bounds for Depth-2 Linear Threshold
  Circuits", authors L. Chen, A. Tal, Y. Wang, STOC 2026, ACM DOI
  10.1145/3798129.3800802. Search snippets are not theorem text.

Consequence, stated plainly: Theorem 1.1 and Theorem 1.2 statements
were NOT verified against opened primary text in this room. The
skeleton fields `Stoc2026Thm11Hyp` / `Stoc2026Thm12Hyp` in
BridgeCodingShadow.lean section 6 are therefore CONDITIONAL-EXTERNAL
on the shapes supplied in the spawn prompt (Thm 1.1: some f in
E^NP, no n^{2.5-eps} THR-over-THR and no same SYM-over-THR circuits;
Thm 1.2: CAPP algorithm in O(2^{n - n^{O(eps)}})), with arithmetic
shadows (`CappTimeShape` via `Nat.nthRoot`, `SuperquadSizeShape`
squared) explicitly labelled as ours. The E^NP caveat is a named
Prop field (`inENP`) over the shadow size function; THR-over-THR,
SYM-over-THR, E^NP and CAPP are not defined in the file. No theorem
text is quoted in the Lean file or here beyond the failed-fetch
evidence above. Re-verification against the ACM/ECCC text is owed
when the hosts are reachable.

## B0 CODING (route (a)), kernel results in BridgeCodingShadow.lean

- `encode : Circ -> Nat` (tag/payload Nat.pair tree code, tags
  0-8) and fuel-bounded `decodeAux`/`decode`, with
  `decode_encode : decode (encode c) = c` (kernel, induction on
  fuel; subcode bounds via Nat.add_le_pair / left_le_pair /
  right_le_pair). Corollary `encode_injective`.
  Direction note: this is the `decode o encode = id` retraction
  asked for in B0. The reverse BridgeData field
  (`encode_decode : forall p, encode (decode p) = p` over all of
  OCode x Nat) is NOT proved and NOT claimed.
- `evalNum acode ocode c : Nat`: packed `pair value (pair queries
  steps)` with `bitOf a i = (a / 2^i) % 2`; iteC selection by
  arithmetic. `evalNum_correct`: equals the packed evalC triple at
  assignment `assign acode` and oracle `fun k => testBit ocode k`.
  `evalNum_val_le_one`: value component in {0,1}.
- `primrec_evalNumFun`: `fun n => evalNum n.unpair.1 n.unpair.2 c`
  is primitive recursive for every c (induction on c; combiners are
  the evalNum arithmetic forms; bit extraction via
  Primrec.nat_div/nat_mod; oracleOf combiner uses (v+1) for 2^v,
  agreeing on v <= 1 by evalNum_val_le_one).
- `exists_evalCode` / `exists_evalCode_apply`: a Nat.Partrec.Code
  with `code.eval (pair acode ocode) = some (evalNum acode ocode c
  + 1)`. The uniform +1 output shift is the Nat.Partrec.of_primrec
  (ENat primcodable encode) convention, recorded in the file, not
  hidden.
- `evalCode_tm2`: via SlotIIAtom section 28
  tm2_execute_translateCodeExt, the code's TM2 compilation halts
  carrying `[evalNum acode ocode c + 1]`. This grounds the packed
  triple as TM2 output data; it does not by itself ground the
  tmCost query currency (see B1).

## B1 GROUNDING, verdict per fragment

BridgeData B1 tmCost form at BridgeInst grade is
`oracleCostBridge O p = tmCost O' (bridgeBeta p) (encode p).1
(encode p).2` (BridgeTransferShadow BridgeData.tm_grounded, with
the Alg-oracle transported along decode; here stated at index-oracle
grade over the replayed objects, as in the transfer record).

- consumed frozen shape (beta = bridgeBeta): DISCHARGED at circuit
  grade by definition (`oracleCostBridge_frozen`, rfl).
- size frozen shape (beta = circSize): DISCHARGED at circuit grade
  by definition (`sizeCost_frozen`, rfl). Matches transfer record
  b1_size_grounded / b1_consumed_grounded.
- steps run-measured frozen form: FALSE
  (`steps_not_frozen_bridge`): no frozen beta represents runCost,
  because branchCirc has empty steps 3 and always-true steps 7 at
  the same Alg point (3 vs 7). Extension of transfer record
  b1_steps_not_frozen to BridgeInst Alg points.
- tmCost form, oracle-free fragment: DISCHARGED
  (`b1_oracleFree_discharged`): for oracleFree c, evalC queries are
  0 under every oracle (`queries_eq_zero_of_oracleFree`), and the
  query-free embedded section-4 code satisfies
  `tmCost O' (bridgeBeta p) (embed code) x = (bridgeBeta p, 0)` at
  every fuel/oracle/input (`embed_tmCost`, via the new
  `embed_snd_eq_zero`: embedded codes make 0 queries on success,
  and tmCost failure is (fuel, 0) by definition). Hence
  oracleCostBridge O p = that tmCost, with beta = bridgeBeta
  (consumed frozen) as the tmCost fuel. This discharges B1 exactly
  on the oracle-free fragment, at consumed-beta fuel.
- tmCost form, oracle fragment (this coding route): GAP STANDS
  (`b1_oracle_fragment_gap`): branchCirc at the always-true oracle
  has oracleCostBridge = (3, 6), while every query-free embedded
  code has tmCost second component 0 at fuel 3, so
  tmCost = (3, 0) != (3, 6). A query-counting OCode coding (one
  whose evaluation actually spends oracle queries per oracle gate)
  is not ruled out; no impossibility for arbitrary codings is
  claimed. GAP_CIRCUIT_TM_GROUNDING therefore stands for: (i) the
  oracle fragment under route (a) embed coding, (ii) the
  run-steps frozen form (proved false, above). It is closed for:
  (iii) consumed and size frozen shapes at circuit grade (rfl),
  (iv) tmCost form on the oracle-free fragment at consumed fuel
  (theorem above).

## VERDICT

- B0: DISCHARGED on Circ by route (a): Nat coding retraction
  `decode_encode` (kernel), primrec packed eval
  (`primrec_evalNumFun`), Partrec.Code (`exists_evalCode`, +1
  output shift recorded), TM2 execution (`evalCode_tm2`). Reverse
  BridgeData encode_decode direction not claimed.
- B1: discharged for oracle-free fragment in tmCost form at
  consumed beta; frozen consumed/size shapes rfl; run-steps frozen
  form FALSE (3 vs 7, proved); oracle fragment GAP stands for this
  coding route with concrete (3,6) vs (3,0) mismatch, no general
  impossibility claimed.
- STOC 2026: CONDITIONAL-EXTERNAL skeleton fields only
  (`Stoc2026Thm11Hyp` with named inENP Prop field, E^NP caveat;
  `Stoc2026Thm12Hyp` CAPP shape). Primary text NOT opened in-room
  (ACM fetch failed; ECCC maintenance page quoted above); theorem
  statements not quoted as verified. Re-verification owed.
- cslib-frontier PR #15860 endpoints: inventory FOUND at clone
  commit 4e3058677529fddd9cbef66184387b976c00e4b0 (table above);
  counting #SAT still open per ThrSAT.lean:755-758. Cited as
  external conditional inputs only; clone not committed.
- No P=NP/P!=NP claim; no circuit lower bound claimed; no filler
  existence claimed beyond the named fragments above.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/:
EXIT=0; #print axioms on all audited theorems (decode_encode,
encode_injective, evalNum_correct, evalNum_val_le_one,
primrec_evalNumFun, exists_evalCode, exists_evalCode_apply,
evalCode_tm2, embed_snd_eq_zero, embed_tmCost,
queries_eq_zero_of_oracleFree, b1_oracleFree_discharged,
b1_oracle_fragment_gap, steps_not_frozen_bridge,
oracleCostBridge_frozen, sizeCost_frozen, stoc_thm11_conditional,
stoc_thm12_conditional): standard trio (propext, Classical.choice,
Quot.sound) or subsets; 0 sorryAx; no native_decide (plain decide
only, on the replayed branchCirc evaluations). Sister files
BridgeInstShadow/BridgeTransferShadow read only, not edited.

Closures searched: B0 Nat coding retraction; primrec packed eval
by circuit induction; Partrec.Code and TM2 grounding of the packed
triple; embed query-count-zero companion lemma; oracle-free B1
discharge; steps-not-frozen and oracle-fragment mismatches at
branchCirc; clone endpoint inventory; STOC host reachability.
Not searched: a query-counting OCode coding for the oracle
fragment; the reverse encode_decode retraction over OCode x Nat;
upstream SymAnd embedding (route (b), incompatibilities recorded);
STOC primary text (hosts unreachable in-room).
