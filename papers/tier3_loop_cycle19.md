# Tier-3 relocation loop — cycle 19 (dial_62: the GROUND CERTIFIES no poly-RANGE T)

Date: 2026-12-23. HEAD ~ad02a440. Carried-blocker (Tier B is a MILESTONE toward
Tier C; full done-when governs). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 19 answer consumed

dial_62 `papers/loop_settlement_dial_62.md` (commit ad02a440): GROUND-TEST candidate
T states (user: "just test it with the ground let the ground decide").

- GROUND: exact P[top=1] by full 2^n enumeration, d=3,4 at n=8..16, d=5 at n=8,10,12;
  cross-checked vs an independent pure-Python bitmask count (12 cells, <1e-12).
- 13-FAMILY candidate spread (count, block, hash, low-rank, moment, boundary,
  correlation, weight-histogram, random-projection, PRF/PRG, advice, learned, exact
  local-sum); exact recursion residual vs ground (res_model = TV(true W_2, pred W_2);
  res=0 <=> T works).
- GROUND VERDICT: (b) NO poly-RANGE T for the general random-wiring circuit, plus
  (c) a partial/conditional T.
  - Natural poly-RANGE candidates: residual > 0 at every n (floor ~1e-2; decays
    ~n^-1 IRM; persists ~1e-2 CYC).
  - Only EXACT states: the local-sum vector / weight histogram -- res=0 but RANGE
    log2|S| ~ 0.83n (EXPONENTIAL).
  - Small-n saturators (block8/lowrank4/randproj8): exact only while the range
    saturates at D_loc; fail as n grows.
  - Moment state: reaches 0 only with k growing (k_min = 2,3,3,4 at n=8,10,12,14).
  - NON-NATURAL (PRF, advice, learned): PRF ~ random hash; learned ~ random hash;
    advice = ground conditional -> trivially 0 for ANY state (law of total
    probability) -- a FALSIFIER, not a recursion. NOTHING the natural ones cannot do.
  - Partial (c): count-measurable read map phi=f(W): res=0, state n+1, every chi.
  - Persistence: tv_l2 > 0 at every n; d=4,5 persist; d=4 gap persists even with
    the exact state at layer 1.
- SHARP CLARIFICATION (the ground forced it): the exact states are POLY-DESCRIPTION
  but EXPONENTIAL-RANGE (D_loc = 102..12154; description O(n log n) bits). A
  recursion must carry a distribution over the RANGE -> the verdict is (b). This IS
  dial_61's D_res = 2^{Theta(n)}, NOT a loophole.
- The GROUND INDEPENDENTLY CERTIFIES dial_61 / WATSON-10: no poly-RANGE T for the
  general depth-3 circuit; non-natural candidates add nothing; the only poly exact
  cover is the count-measurable / aligned stratum.

## Disposition (GROUND-CERTIFIED TERMINUS)

- The carried track is closed BY THE GROUND (not by search): no poly-RANGE T for the
  general depth-3 circuit.
- The only poly exact cover = the count-measurable / aligned stratum (dial_61).
- The obstruction is the RANGE (a distribution over the state range), not the
  description length -- the exact resolution of dial_61's D_res=2^{Theta(n)}.
- NO new room (the ground has decided; a further room would rename).
- This SUPERSEDES the search-only verdicts: dial_61/WATSON-10 are now ground-certified.

## Route ledger (carried blocker, GROUND-CERTIFIED)

- MOMENT/TAIL: CLOSED. LITERAL/BIG wire route: capped E=7/2.
- DEPTH STRATUM: recursion EXCH exact on {chi=0} U {count-measurable phi}; general
  circuit: NO poly-RANGE T (ground-certified, dial_62). The depth-d problem needs
  the SAME T once; T does not exist in poly range.
