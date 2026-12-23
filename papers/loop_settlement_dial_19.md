# Loop settlement_dial_19: uniform k-vs-size tradeoff theorem (all-functions form) + TM2 overhead exponent per direction

Scope: Tier C frontier link, M7/M8 follow-up. No P=NP/P!=NP claim,
no TC0 claim; milestone-only labels carried. HEAD at start:
dial_18 `85615c2e`, clean for our files.

DECIDES: (1) counting bound on clocked-code behaviors —
explicit B(s,k,N), dial_18 endpoints as theorem, SAT-specific
scope; (2) TM2 overhead exponent a per direction.
HOURS: derivations + kernel counting proof; one build (with
in-room fixes, receipts). PRIOR: dial_18 (finite coherence
PASS, k(N) table, overhead arithmetic), SettlementShadow
RouteAObject fields, SlotIIAtom §32 + :3790.

## 1. COUNTING TRADEOFF: all-functions theorem proved; SAT-specific obstruction does not follow (exact scope)

Kernel (§25, EXIT=0 recorded in receipts): injective encoding
`encodeOCode : SlotIIAtom.OCode → Nat` (constructor offsets
mod 4; injectivity by constructor cases + Nat.unpair_pair),
hence `card_codes_encode_le`: codes with encoding ≤ M number
≤ M+1. Behavior counting under *canonical fuel*
`fuel(x) = (x.length+2)^k` (fuel determined by k and length —
the RouteAObject setting where fuel is an arbitrary field
function is addressed below): each code realizes exactly one
behavior (truncated evaluation as a function of length-≤N
inputs), so behaviors realizable with encoding ≤ M number
≤ M+1. Prescribed arbitrary tables on inputs of length ≤ N
number `2^{2^{N+1}}` (inputs: 2^{N+1}−1 strings; functions:
2^{#inputs}); realizing *all* of them needs M+1 ≥ that count,
i.e. encoding bit-length ≥ #inputs = 2^{N+1}−1 bits —
dial_18's table endpoint (code size Θ(2^N)) as theorem.
Exhaustive-evaluator endpoint: small code (size O(N) nodes,
encoding ≤ 2^{poly(N)}), canonical fuel needs
(ℓ+2)^k ≥ 2^ℓ for all ℓ≤N with the *same* k across lengths
in one RouteAObject: k ≥ max_ℓ ℓ/log₂(ℓ+2) = Θ(N/log N)
(dial_18 exact table k(N)=⌈N/log₂(N+2)⌉: 3,4,4,5,6,9,15 at
N=8,12,16,20,30,50,100).
SAT-specific scope (honest): Route A needs *one* behavior
(SAT), not all tables. Counting gives no obstruction to a
single short code with fixed k realizing SAT — that code's
existence is M7 itself. With fuel as a free field function
(RouteAObject as stated), behaviors ≤ #codes × #fuel-profiles
(fuel values ≤ (N+2)^k on 2^{N+1} inputs: log-count
≈ 2^{N+1}·k·log₂(N+2) dominates) — counting is vacuous.
Trace remark (what counting does prove): for canonical-fuel
codes, behaviors ≤ M+1 is a true tradeoff theorem (all-
functions realizing arbitrary tables needs encoding bits
≥ inputs); it does not imply any k(N) lower bound for SAT
specifically, and no such bound is claimed. Disposition:
**tradeoff theorem (all-functions form) proved kernel-side;
SAT-specific counting obstruction: NONE — uniform-k
disposition remains exactly M7 open**, with dial_18's
endpoints now theorems at the all-functions level.

## 2. TM2 OVERHEAD EXPONENT PER DIRECTION

Direction A (TM2→OCode checker, SlotIIAtom §32, :4252):
`TM2SimByOCode`: ∃ chk q, fuel = q.eval(c.1+c.2) — polynomial
in the cost components, *independent of TM2 runtime t*.
In §24 field form (`tm2Steps t ≤ t^{a+1}+t` with t = OCode
steps): the checker direction has overhead polynomial in
*input cost*, not in steps: exponent in cost is deg q
(absorbed at poly grade, banked
`TMConstructivePoly.of_tm2_of_sim`); in runtime-shape terms
(log₂ total vs log₂ input cost) it is log-additive:
**a = 0 form achievable** (fuel ≤ poly(cost) ⇒ log fuel =
O(log cost), no exponent multiplication). Census M8
direction (TM2-to-OCode simulation, dial_16 quote) is this
direction: shape preserved, banked.
Direction B (OCode→TM2, `tm2_execute_translateCodeExt` :3790):
tc depends on (c, n) (non-uniform), statement carries no
step bound. Unary-output family: codes c_n computing 2^n by
prec recursion (OCode steps O(n): each recursion step is one
OEvalnQ step regardless of nat magnitude, SlotIIAtom:506ff
step semantics); TM2 halted configuration must carry output
[2^n] in unary (list length 2^n, :3791-3795 `halt <$> map
fun mm => [mm]`), so TM2 steps ≥ 2^n while OCode steps
≤ n+1: ratio super-polynomial — **no finite a works for the
tr route**: `tm2Steps(n) ≤ opSteps(n)^{a+1}` fails for every
fixed a (2^n ≰ (n+1)^{a+1}). §25 field
`MissingLemma_TM2ReverseOverheadHyp` (lower: 2^n ≤
tm2Steps n; upper_op: opSteps n ≤ n+1) binds exactly this
family shape; projection `tm2ReverseOverhead_conditional`.
Verdict per direction: **TM2→OCode (census M8 direction):
a=0/poly-grade preserved (banked); OCode→TM2 via tr route:
no finite a (unary blowup exact term)**. A uniform
OCode→TM2 translation with finite a would need a different
compilation (binary output encoding) — not in banked
statements; named as the residual field
`MissingLemma_TM2OverheadHyp` at the a-value per direction:
a=0 (checker, modulo cost≤steps accounting), a=∞/none
(tr route).

## DOPPLER

Cluster: tradeoff/overhead terms. N_before 2 (uniform-k
obstruction hoped; overhead exponent per direction);
N_after 2 (all-functions tradeoff theorem — SAT scope closed
negatively; reverse-route unary term); net 0 (obstruction
term closed as all-functions-only, SAT term spawned as the
exact non-obstruction statement); zoom +1 (encoding count);
error_named yes (M+1 code bound kernel-proved; 2^n ≤
tm2Steps vs opSteps ≤ n+1 family). ETA undefined.

## STOP

Counting: tradeoff theorem for arbitrary-function realization
(codes ≤ M+1 behaviors; tables need encoding ≥ 2^N bits or
canonical-fuel exponent k(N)=Θ(N/log N) for exhaustive codes);
SAT-specific uniform-k counting obstruction: none — M7 open
exactly as before. TM2: checker direction a=0/poly preserved
(banked); reverse tr route no finite a (unary family).
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §25 append (attempt 4; failures were in-room proof
  engineering only: nested `cases with`/rcases pattern syntax
  in the injectivity proof (rewritten with plain `cases b` +
  helper lemma), literal unicode-escape artefacts in variable
  names (repaired by chr() script), and a Finset.mem_range simp
  no-progress (replaced by term proof). Final build clean.)
- Axioms: all `#print axioms` (119 incl. three new §25 prints)
  subsets of trio or none (`encodeOCode_injective`,
  `card_codes_encode_le` trio); `sorryAx` none in final build;
  source grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `85615c2e` (dial_18), dial_17 `8d980b0e` beneath;
  finish-check tip in room report; our files only here.
- Background brute-force L1 script (dial_09 composed families)
  completed during this loop; values consistent with FWHT
  numbers quoted in dial_09 (Maj∘AND 8.188–29.314, Maj∘Maj
  7.0–50.728) — no dial_19 number depends on it.
