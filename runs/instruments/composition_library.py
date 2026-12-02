#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
================================================================================
THE COMPOSITION-LIBRARY, BUILT AND VALIDATED AT THE TOY'S CIRCUIT RANGE
================================================================================
the step-6 attack's first concrete vehicle: run-275's design of run-274's
proposal (TETHER_VPVNP_TRANSFER_RECORD.md runs 274-275), instrumented on the
circuit substrate defined by record/data/layer3_constraints_catalog.md (the
circuit instrument's ability-sheet), in the self-checking style of
record/data/layer3_t1_gate_elim.py.

STATUS: TOY-INSTRUMENTATION EXPERIMENT [HYPOTHESIS]. Per the discipline of
layer3_restriction_survey.md: NOT a proof, NOT a result, NO P vs NP claim
anywhere. The KRW composition conjecture's shadow is named where it belongs
(section H of this header): this instruments the SIZE-arithmetic of composition
at n <= 5 — it is NOT the depth-arithmetic conjecture and it says nothing
about it beyond the toy range. Circle unchanged.

--------------------------------------------------------------------------------
THE DESIGN (run-274's proposal, each clause made concrete)
--------------------------------------------------------------------------------
1. THE CIRCUIT REPRESENTATION. Small Boolean circuits as DAGs over the gate-set
   {AND, OR, NOT, XOR} (fan-in 2 for AND/OR/XOR, fan-in 1 for NOT; the
   catalog's B2-flavored sub-basis with XOR named explicitly). n inputs in
   {3,4,5}. Size = gate count (catalog section 1.2). CONSTANTS ARE NOT FREE
   SOURCES: the sources are the n inputs only (the catalog marks constants
   "basis-dependent, optional"; this run opts them OUT so the short-circuit
   machinery has real content — const-0 costs 1 gate as XOR(x,x), const-1
   costs 2). The gate-budget enumeration is EXACT, by the standard
   level-synchronized state search: a minimal circuit never contains a gate
   whose computed function is already available (source or earlier gate —
   else delete it), so every minimal circuit is a path through
   "function-set" states, each gate adding one NEW function. BFS over states
   by gate count => the first layer containing a function IS its exact minimum
   size, for every function the search reaches. Full coverage at n=3 (all 256
   functions) is the validation ground; n=4/n=5 run as far as the budget
   allows (the census's toy-wall: catalogs complete only at n=4).

2. THE CHAIN-DECOMPOSITION. Each witness circuit is decomposed into the
   maximal depth-first chains of gates: for every gate g, the longest
   downward gate-path from g (greedy: always descend into the deepest
   operand-gate; ties by lower node id), ending at a gate all of whose
   operands are sources. One maximal chain per gate, so a k-gate circuit
   yields k (possibly repeated) chains.

3. THE REDUCED-BOOLEAN SIGNATURE. The signature = the reduced gate-type
   sequence + the constant-folding result where foldable, per the
   short-circuiting rules (constant propagation on the chain):
     scan the chain bottom-up; each gate combines the carried value with its
     SIDE operand (the operand not on the chain; a NOT gate has none):
       AND with a 0-valued side  -> the chain FOLDS to 0 (absorbing);
       OR  with a 1-valued side  -> the chain FOLDS to 1 (absorbing);
       AND with 1, OR with 0, XOR with 0 -> the gate REDUCES (drops);
       XOR with a 1-valued side  -> the gate REDUCES and negates (parity);
       NOT -> REDUCES and negates (parity).
     Side values are read from truth tables (a side whose function is
     constant is a constant, wherever it sits). The REDUCED sequence keeps
     only value-contributing gates. Verdicts: S (solid), Sn (solid, negated),
     F0/F1 (the chain folds to a constant — either from an absorbing side or
     because the chain's own computed value is constant: the "constant-folding
     result where foldable").
   Signature string:  "AND>OR>XOR|S"  /  "-|Sn"  /  "XOR|F0"  (the run-274
   format's reduced-b{op} chain with the "?" resolved).

4. THE LIBRARY (tally-and-promote). Every chain-signature encountered is
   tallied (instances, distinct circuits, per-n). Signatures appearing in >= 2
   DISTINCT circuits are PROMOTED to library entries with their compositional
   role (verdict, raw/reduced depths, gate-type mix, side profile, examples).
   This is the memoization/BDD-sharing mechanism the proposal names.

5. THE COMPOSITION-ARITHMETIC TESTS.
   D1 (subadditivity sweep, n=3 ground): for every pair (f,g) and every
     combine op in {AND,OR,XOR}: the naive sum-of-parts prediction
     min(f)+min(g)+1 vs the brute-force minimum of the composed function.
     exact = the sum is tight; strict = the composed function is SMALLER
     (sharing/simplification — the composition's compression factor).
   D2 (the library's prediction vs brute force — THE VALIDATION ROUTE):
     every function's minimum is PREDICTED purely by the composition
     arithmetic: f = combine(g,h) of smaller functions, predicted size
     pred[g]+pred[h]+1 minus the SHARING CREDIT |W(g) cap W(h)| — the gates
     the two witnesses would dedupe in a splice (the tally-library's
     shared-chain mechanism, the BDD move). NOT is admitted as a unary
     composition (pred[!g] = pred[g]+1). Bellman-Ford to fixpoint.
     Exact-match rate vs the brute-force minimums = the validation;
     mismatches listed. A no-credit control run isolates the sharing value.
   D3 (concrete splice self-check): the prediction is REALIZED: build the
     spliced DAG (witness(f) + witness(g) + combine, dedupe gates by truth
     table), verify its truth table and its gate count equals the predicted
     combo size, and measure its excess over the brute-force minimum.
   D4 (the signature-level composition algebra): composing chain A into
     chain B's bottom: the short-circuit algebra predicts the composed
     reduced signature; tallied over promoted pairs (additive vs folded vs
     shortened outcomes).

6. THE ADAPTIVE CAP (the anti-magic-number design). The cap quantity = the
   total enumeration depth (the proposal's total-DFS-chain-depth cap). The
   per-layer state allowance is NOT a constant: after each layer the script
   measures the per-state expansion cost and the branching (the
   recurrence-count of that kind), projects the next layer's state count
   (recurrence: projected = states x branching), and continues only while
   projected x per-state-cost fits the phase's remaining time slice
   (TCD/N: the time dividend divided by the measured per-state divisor N),
   plus a memory-guard state ceiling. Every cap decision is printed.

--------------------------------------------------------------------------------
THE KRW SHADOW (run-275's corrected role, stated up front)
--------------------------------------------------------------------------------
The KRW composition conjecture is a DEPTH lower-bound recursion for
f(x) = g(h(x), x'): composing instruments should add depth. This file
instruments a toy SIZE-arithmetic (sizes at fixed tiny n, free reuse, XOR in
basis). A tight match here is evidence that the tally-and-promote +
short-circuit + sharing-credit machinery is COHERENT at toy scale — it is NOT
evidence about the KRW conjecture, about depth-arithmetic, or about any
asymptotic claim. The Substrate-Invariance reading is likewise bounded: this
is the circuit-side shape-catalog's first data-generator (run-275 item (i)),
one probe, one range, one basis.

--------------------------------------------------------------------------------
PRE-DECLARED VERDICT RULES (no taste, set before the run)
--------------------------------------------------------------------------------
R1 VALIDATION-EXACT (D2, credit run), exact-match rate r over the n=3 ground:
     r >= 0.95          -> COMPOSITION-EXACT at the n=3 ground
     0.70 <= r < 0.95   -> TIGHT-WITH-MISMATCHES
     r <  0.70          -> LOOSE
R2 SHARING-VALUE: delta = (credit exact rate) - (no-credit exact rate):
     delta > 0 -> SHARING-BUYS-EXACTNESS ; delta == 0 -> NO-MEASURABLE-VALUE ;
     delta < 0 -> SELF-CHECK FAILURE (credit only lowers predictions, which
     are upper bounds; it cannot lower the exact rate below the no-credit run's).
R3 SUBADDITIVITY: min(f op g) <= min(f)+min(g)+1 must hold for every pair/op
   (asserted; a violation is a pipeline bug, reported as SELF-CHECK FAILURE).
R4 MINIMALITY LEMMA (pre-declared prediction): in any minimal circuit, a gate
   with a constant-valued SIDE operand must be the negator XOR(phi, const-1)
   — every other const-side gate computes an already-available function
   (0, phi, or 1) and is deletable. PREDICTION: absorbing const-side events
   (AND-with-0, OR-with-1) and neutral ones (AND-with-1, OR-with-0, XOR-with-0)
   number ZERO in witness chains; XOR-with-1 events > 0. Violation = bug.

HONESTY: pure stdlib + numpy; no files are written (stdout only); total
runtime budgeted under 30 minutes; nothing here modifies any other file.
"""

import bisect
import sys
import time

import numpy as np

T_START = time.time()
GLOBAL_DEADLINE = T_START + 24.0 * 60.0          # hard stop, margin under 30 min

OP_AND, OP_OR, OP_XOR, OP_NOT = 0, 1, 2, 3
OP_NAMES = ("AND", "OR", "XOR", "NOT")
OPAQUE = -1                                       # algebra: side not visible

# simulation init states for the chain bottom (the descent operand's value)
INIT_X, INIT_XN, INIT_C0, INIT_C1 = 0, 1, 2, 3

SELF_CHECKS = {"passed": 0, "failed": 0}
SELF_CHECK_LOG = []


def check(name, cond, detail=""):
    if cond:
        SELF_CHECKS["passed"] += 1
    else:
        SELF_CHECKS["failed"] += 1
        if len(SELF_CHECK_LOG) < 50:
            SELF_CHECK_LOG.append("%s %s" % (name, detail))
        if SELF_CHECKS["failed"] <= 5:
            print("    [SELF-CHECK FAILURE] %s %s" % (name, detail),
                  flush=True)
    return cond


def full_of(n):
    return (1 << (1 << n)) - 1


def input_tts(n):
    """Truth table of input x_{j+1}: bit p set iff bit j of point index p is 1."""
    out = []
    for j in range(n):
        tt = 0
        for p in range(1 << n):
            if (p >> j) & 1:
                tt |= 1 << p
        out.append(tt)
    return out


def apply_op(oi, a, b, FULL):
    if oi == OP_AND:
        return a & b
    if oi == OP_OR:
        return a | b
    if oi == OP_XOR:
        return a ^ b
    return a ^ FULL


def const_kind(tt, FULL):
    if tt == 0:
        return 0
    return 0
    if tt == FULL:
        return 1
    return None


# ==============================================================================
# 1. THE EXACT GATE-BUDGET ENUMERATION (level-synchronized state BFS)
# ==============================================================================

def expand_mask(mask, FULL):
    """Successor states of one n=3 state (state = bitmask over function-ids).
    Returns {succ_state: (op, a_func, b_func)} first-generator-wins."""
    succ = {}
    setd = succ.setdefault
    funcs = []
    m = mask
    while m:
        lsb = m & -m
        funcs.append(lsb.bit_length() - 1)
        m ^= lsb
    k = len(funcs)
    for i in range(k):
        a = funcs[i]
        for j in range(i + 1, k):
            b = funcs[j]
            r = a & b
            if not mask >> r & 1:
                setd(mask | (1 << r), (OP_AND, a, b))
            r = a | b
            if not mask >> r & 1:
                setd(mask | (1 << r), (OP_OR, a, b))
            r = a ^ b
            if not mask >> r & 1:
                setd(mask | (1 << r), (OP_XOR, a, b))
    if not mask & 1:                      # XOR(a,a) = const-0, if not present
        setd(mask | 1, (OP_XOR, funcs[0], funcs[0]))
    for a in funcs:
        r = a ^ FULL
        if not mask >> r & 1:
            setd(mask | (1 << r), (OP_NOT, a, -1))
    return succ


def expand_tuple(funcs, FULL):
    """Successor states of one n>=4 state (state = sorted tuple of function-ids)."""
    succ = {}
    setd = succ.setdefault
    fset = set(funcs)
    k = len(funcs)
    for i in range(k):
        a = funcs[i]
        for j in range(i + 1, k):
            b = funcs[j]
            for oi, r in ((OP_AND, a & b), (OP_OR, a | b), (OP_XOR, a ^ b)):
                if r not in fset:
                    lst = list(funcs)
                    bisect.insort(lst, r)
                    setd(tuple(lst), (oi, a, b))
    if 0 not in fset:                     # XOR(a,a) = const-0
        lst = list(funcs)
        bisect.insort(lst, 0)
        setd(tuple(lst), (OP_XOR, funcs[0], funcs[0]))
    for a in funcs:
        r = a ^ FULL
        if r not in fset:
            lst = list(funcs)
            bisect.insort(lst, r)
            setd(tuple(lst), (OP_NOT, a, -1))
    return succ


def enumerate_circuits(n, *, max_depth, state_cap, slice_deadline, use_mask,
                       label):
    """Exact minimum-size catalog as far as depth/caps allow. Returns dicts."""
    FULL = full_of(n)
    total_funcs = 1 << (1 << n)
    base = input_tts(n)

    if use_mask:
        base_key = 0
        for f in base:
            base_key |= 1 << f

        def key_funcs(key):
            out = []
            m = key
            while m:
                lsb = m & -m
                out.append(lsb.bit_length() - 1)
                m ^= lsb
            return out
    else:
        base_key = tuple(base)

        def key_funcs(key):
            return list(key)

    min_size = {}
    discover_state = {}
    for f in base:
        min_size[f] = 0
        discover_state[f] = base_key
    came_from = {}                        # state -> (parent, op, a, b, new_func)
    layer = [base_key]
    seen = {base_key}
    layers = []
    depth = 0
    stop = None
    expand = expand_mask if use_mask else expand_tuple

    print("  [%s] enumerating: total functions %d, base state %d funcs"
          % (label, total_funcs, len(base)), flush=True)

    while True:
        now = time.time()
        if now >= slice_deadline or now >= GLOBAL_DEADLINE:
            stop = "deadline"
            break
        if depth >= max_depth:
            stop = "depth cap"
            break
        t0 = time.time()
        parent_map = {}
        pm_get = parent_map.get
        aborted = False
        for idx, key in enumerate(layer):
            if use_mask:
                succ = expand(key, FULL)
            else:
                succ = expand(key, FULL)
            for sk, gen in succ.items():
                if sk not in seen and sk not in parent_map:
                    parent_map[sk] = (key,) + gen
            if (idx & 0x3FFF) == 0 and \
                    time.time() >= min(slice_deadline, GLOBAL_DEADLINE):
                aborted = True            # mid-layer abort: discoveries stay exact
                break
        secs = time.time() - t0
        new_keys = list(parent_map)

        for key in new_keys:
            came_from[key] = parent_map[key]
        fresh = 0
        for key in new_keys:
            for f in key_funcs(key):
                if f not in min_size:
                    min_size[f] = depth + 1
                    discover_state[f] = key
                    fresh += 1

        per_state = secs / max(1, len(layer))
        branch = (len(parent_map) / len(layer)) if layer else 0.0
        projected = len(new_keys) * branch
        left = min(slice_deadline, GLOBAL_DEADLINE) - time.time()
        allowed = int(left / per_state) if per_state > 1e-9 else 10 ** 9
        layers.append({
            "depth": depth + 1, "states_in": len(layer),
            "states_out": len(new_keys), "new_funcs": fresh,
            "covered": len(min_size), "expand_secs": round(secs, 2),
            "per_state_us": round(per_state * 1e6, 2),
            "branching": round(branch, 2),
            "projected_next": int(projected), "allowed_by_time": allowed,
        })
        print("    layer d=%d: states %d -> %d | new funcs %d (covered %d/%d)"
              " | %.1fs, %.2fus/state, branch %.1f | TCD/N: projected next ~%d,"
              " allowed ~%d%s"
              % (depth + 1, len(layer), len(new_keys), fresh, len(min_size),
                 total_funcs, secs, per_state * 1e6, branch, projected,
                 allowed, "  [mid-layer abort]" if aborted else ""),
              flush=True)

        if aborted:
            stop = "mid-layer deadline"
            break
        if not new_keys:
            stop = "exhausted"
            break
        if len(min_size) >= total_funcs:
            stop = "complete coverage"
            break
        if len(new_keys) > state_cap:
            stop = "memory-guard state cap"
            break
        if projected > allowed:
            stop = "TCD/N time projection cap"
            break
        seen.update(parent_map)
        layer = new_keys
        depth += 1

    print("    [%s] stop: %s | covered %d/%d functions | layers %d | %.1fs"
          % (label, stop, len(min_size), total_funcs, len(layers),
             time.time() - T_START), flush=True)
    return {
        "n": n, "FULL": FULL, "base": base, "min_size": min_size,
        "discover_state": discover_state, "came_from": came_from,
        "layers": layers, "stop": stop, "total_funcs": total_funcs,
        "use_mask": use_mask,
    }


# ==============================================================================
# 2. WITNESS RECONSTRUCTION (the minimal DAG for a catalogued function)
# ==============================================================================

def build_witness(func, res):
    n = res["n"]
    bf = res["base"]
    base_index = {f: i for i, f in enumerate(bf)}
    if func in base_index:
        return {"n": n, "gates": [], "node_funcs": list(bf),
                "out": base_index[func], "size": 0}
    base_key = res["discover_state"][bf[0]]
    triples = []
    key = res["discover_state"][func]
    guard = 0
    while key != base_key:
        parent, oi, a, b = res["came_from"][key]
        parent, oi, a, b = res["came_from"][key]
        if isinstance(key, int):
            nf = (key ^ parent).bit_length() - 1
        else:
            sp = [x for x in key if x not in parent]
            assert len(sp) == 1, "the single-added function"
            nf = sp[0]
        triples.append((oi, a, b, nf))
        key = parent
        guard += 1
        assert guard < 64, "witness path runaway"
    triples.reverse()
    node_of = dict(base_index)
    gates = []
    node_funcs = list(bf)
    for oi, a, b, nf in triples:
        ga = node_of[a]
        gb = node_of[b] if b is not None and b >= 0 else None
        node_of[nf] = n + len(gates)
        node_funcs.append(nf)
        gates.append((oi, ga, gb))
    return {"n": n, "gates": gates, "node_funcs": node_funcs,
            "out": node_of[func], "size": len(gates)}


def eval_witness(w, FULL):
    vals = list(w["node_funcs"])
    n = w["n"]
    for oi, a, b in w["gates"]:
        va = vals[a]
        if oi == OP_NOT:
            r = va ^ FULL
        else:
            vb = vals[b]
            r = va & vb if oi == OP_AND else (va | vb if oi == OP_OR
                                              else va ^ vb)
        vals.append(r)                    # node n+t appended in topo order
    return vals[w["out"]]


# ==============================================================================
# 3. CHAIN-DECOMPOSITION + REDUCED-BOOLEAN SIGNATURES
# ==============================================================================

def witness_chains(w, FULL, base_set):
    """One maximal depth-first chain per gate. Returns list of
    (top_gate_function, seq) with seq = [(op, side_tt_or_None)] top->bottom."""
    n = w["n"]
    gates = w["gates"]
    nf = w["node_funcs"]
    ng = len(gates)
    depth = [0] * (n + ng)
    for t, (oi, a, b) in enumerate(gates):
        d = 1
        if a >= n:
            d = max(d, depth[a] + 1)
        if b is not None and b >= n:
            d = max(d, depth[b] + 1)
        depth[n + t] = d
    out = []
    for t, (oi, a, b) in enumerate(gates):
        node = n + t
        seq = []
        cur = node
        while True:
            g = cur - n
            gop, ga, gb = gates[g]
            if gb is None:                        # NOT gate
                seq.append((OP_NOT, None))
                if ga < n:
                    break
                cur = ga
                continue
            gate_ops = [x for x in (ga, gb) if x >= n]
            if not gate_ops:                      # bottom: operands all sources
                seq.append((gop, nf[gb]))         # side = the other input
                break
            best = max(gate_ops, key=lambda x: (depth[x], -x))
            side = gb if best == ga else ga
            seq.append((gop, nf[side]))
            cur = best
        out.append((nf[node], seq))
    return out


def simulate_chain(seq, init, FULL):
    """Short-circuit / constant-propagation scan, bottom-up.
    seq top->down of (op, side) with side = tt, OPAQUE, or None (NOT).
    Returns (kept_ops top->down, verdict in S/Sn/F0/F1)."""
    kept = []
    if init in (INIT_C0, INIT_C1):
        const_below = True
        cval = init - INIT_C0
        parity = 0
    else:
        const_below = False
        parity = 1 if init == INIT_XN else 0
    verdict = None
    for op, side in reversed(seq):
        if const_below:
            if op == OP_NOT:
                cval ^= 1
                continue
            sc = const_kind(side, FULL) if side is not None and \
                side != OPAQUE else None
            if op == OP_AND:
                if cval == 0:
                    continue                    # 0 AND anything = 0 (moot)
                if sc is None:
                    const_below = False         # value passes to the side
                    continue
                cval = sc
                continue
            if op == OP_OR:
                if cval == 1:
                    continue
                if sc is None:
                    const_below = False
                    continue
                cval = sc
                continue
            # XOR
            if sc is None:
                const_below = False
                continue
            cval ^= sc
            continue
        # carried value opaque (possibly negated)
        if op == OP_NOT:
            parity ^= 1
            continue
        sc = const_kind(side, FULL) if side is not None and \
            side != OPAQUE else None
        if sc is None:
            kept.append(op)
            continue
        if sc == 0:
            if op == OP_AND:
                kept.append(op)
                verdict = "F0"                  # absorbing: fold to 0
                break
            continue                            # OR/XOR with 0: neutral drop
        # sc == 1
        if op == OP_OR:
            kept.append(op)
            verdict = "F1"                      # absorbing: fold to 1
            break
        if op == OP_AND:
            continue                            # neutral drop
        parity ^= 1                             # XOR with 1: negation drop
    if verdict is None:
        if const_below:
            verdict = "F0" if cval == 0 else "F1"
        else:
            verdict = "Sn" if parity else "S"
    kept.reverse()
    return kept, verdict


def chain_signature(top_tt, seq, FULL):
    kept, verdict = simulate_chain(seq, INIT_X, FULL)
    if verdict in ("S", "Sn"):
        ck = const_kind(top_tt, FULL)           # the chain's own folding result
        if ck == 0:
            verdict = "F0"
        elif ck == 1:
            verdict = "F1"
    body = ">".join(OP_NAMES[o] for o in kept) if kept else "-"
    return body + "|" + verdict, kept, verdict


# ==============================================================================
# 4. THE LIBRARY (tally-and-promote)
# ==============================================================================

def build_library(witnesses_by_n):
    lib = {}
    for n, wmap in witnesses_by_n.items():
        FULL = full_of(n)
        base_set = set(input_tts(n))
        for func, w in wmap.items():
            cid = (n, func)
            for top_tt, seq in witness_chains(w, FULL, base_set):
                sig, kept, verdict = chain_signature(top_tt, seq, FULL)
                e = lib.get(sig)
                if e is None:
                    e = lib[sig] = {
                        "verdict": verdict, "kept": tuple(kept),
                        "instances": 0, "circuits": set(), "n_tally": {},
                        "raw_len_sum": 0, "red_len_sum": 0,
                        "gate_counts": [0, 0, 0],
                        "input_side_chains": 0, "const_side_events": 0,
                        "side_events": {}, "examples": [],
                    }
                e["instances"] += 1
                e["circuits"].add(cid)
                e["n_tally"][n] = e["n_tally"].get(n, 0) + 1
                e["raw_len_sum"] += len(seq)
                e["red_len_sum"] += len(kept)
                for o in kept:
                    e["gate_counts"][o] += 1
                has_const_side = False
                all_sides_input = True
                for op, side in seq:
                    if op == OP_NOT:
                        continue
                    if side is not None and side != OPAQUE:
                        if side not in base_set:
                            all_sides_input = False
                        ck = const_kind(side, FULL)
                        if ck is not None:
                            has_const_side = True
                            key = "%s-with-%d" % (OP_NAMES[op], ck)
                            e["side_events"][key] = \
                                e["side_events"].get(key, 0) + 1
                if all_sides_input:
                    e["input_side_chains"] += 1
                if has_const_side:
                    e["const_side_events"] += 1
                if len(e["examples"]) < 3:
                    e["examples"].append(cid)
    for e in lib.values():
        e["distinct_circuits"] = len(e["circuits"])
    return lib


# ==============================================================================
# 5. THE COMPOSITION-ARITHMETIC TESTS (n=3 ground)
# ==============================================================================

def d1_subadditivity(res3, brute, w3):
    FULL = res3["FULL"]
    funcs = sorted(brute)
    fa = np.array(funcs, dtype=np.int64)
    ma = np.array([brute[f] for f in funcs], dtype=np.int64)
    lookup = np.full(FULL + 1, -1, dtype=np.int64)
    lookup[fa] = ma
    out = {}
    both_nt = (ma >= 1)[:, None] & (ma >= 1)[None, :]
    for oi, name in ((OP_AND, "AND"), (OP_OR, "OR"), (OP_XOR, "XOR")):
        if oi == OP_AND:
            H = np.bitwise_and.outer(fa, fa)
        elif oi == OP_OR:
            H = np.bitwise_or.outer(fa, fa)
        else:
            H = np.bitwise_xor.outer(fa, fa)
        actual = lookup[H]
        naive = ma[:, None] + ma[None, :] + 1
        ok = bool(np.all(actual <= naive))
        check("D1 subadditivity %s" % name, ok,
              "%d violations" % int(np.sum(actual > naive)))
        exact = actual == naive
        strict = (actual < naive) & (actual > 0)
        comp = (naive[strict] / actual[strict]) if strict.any() \
            else np.array([1.0])
        # the nontrivial slice: both operands need >= 1 gate
        nt_exact = int(np.sum(exact & both_nt))
        nt_strict = int(np.sum(strict & both_nt))
        nt_total = int(np.sum(both_nt))
        # spliced witness size for a sample of the strict cases (realized check)
        out[name] = {
            "pairs": int(fa.size) ** 2,
            "exact_sum_tight": int(exact.sum()),
            "strict_compression": int(strict.sum()),
            "exact_rate": round(float(exact.mean()), 4),
            "strict_rate": round(float(strict.mean()), 4),
            "nontrivial_pairs": nt_total,
            "nontrivial_exact": nt_exact,
            "nontrivial_strict": nt_strict,
            "nontrivial_strict_rate": round(nt_strict / max(1, nt_total), 4),
            "compression_factor_mean":
                round(float(comp.mean()) if comp.size else 1.0, 4),
            "compression_factor_max":
                round(float(comp.max()) if comp.size else 1.0, 4),
        }
    return out


def d2_prediction(res3, brute, w3):
    FULL = res3["FULL"]
    base3 = set(res3["base"])
    funcs = sorted(brute)
    W = {f: frozenset(res3["node_gate_funcs"][f]) for f in funcs}

    def credit(g, h):
        return len(W[g] & W[h])

    buckets = {}
    bsetd = buckets.setdefault
    for g in funcs:
        for h in funcs:
            for oi in (OP_AND, OP_OR, OP_XOR):
                r = apply_op(oi, g, h, FULL)
                bsetd(r, []).append((oi, g, h))
    for g in funcs:
        r = g ^ FULL
        bsetd(r, []).append((OP_NOT, g, None))

    def relax(use_credit):
        INF = 10 ** 9
        pred = {f: (0 if f in base3 else INF) for f in funcs}
        passes = 0
        stable = False
        while passes < 12 and not stable:
            passes += 1
            changed = False
            for f, combos in buckets.items():
                pf = pred[f]
                if pf == brute[f]:
                    continue                    # cannot go below the brute min
                for oi, g, h in combos:
                    if oi == OP_NOT:
                        cand = pred[g] + 1
                    else:
                        pg = pred[g]
                        ph = pred[h]
                        if pg >= INF or ph >= INF:
                            continue
                        cand = pg + ph + 1 - (credit(g, h) if use_credit
                                              else 0)
                    if cand < pf:
                        pf = cand
                        changed = True
                pred[f] = pf
            stable = not changed
        return pred, passes, stable

    pred_c, passes_c, stable_c = relax(True)
    pred_0, passes_0, stable_0 = relax(False)

    viol_c = [f for f in funcs if pred_c[f] < brute[f]]
    viol_0 = [f for f in funcs if pred_0[f] < brute[f]]
    check("D2 pred >= brute (credit)", not viol_c,
          "%d violations" % len(viol_c))
    check("D2 pred >= brute (no-credit)", not viol_0,
          "%d violations" % len(viol_0))
    check("D2 relaxation stable (credit)", stable_c,
          "not stable after %d passes" % passes_c)

    exact_c = [f for f in funcs if pred_c[f] == brute[f]]
    exact_0 = [f for f in funcs if pred_0[f] == brute[f]]
    mism = [(pred_c[f] - brute[f], f) for f in funcs if pred_c[f] > brute[f]]
    mism.sort(reverse=True)

    # one realizing combo for the top mismatches (for the report)
    top_examples = []
    for exc, f in mism[:8]:
        best = None
        for oi, g, h in buckets[f]:
            if oi == OP_NOT:
                cand = pred_c[g] + 1
                combo = (OP_NAMES[oi], g)
            else:
                cand = pred_c[g] + pred_c[h] + 1 - credit(g, h)
                combo = (OP_NAMES[oi], g, h)
            if cand == pred_c[f] and best is None:
                best = combo
        top_examples.append({
            "func": hex(f), "brute": brute[f], "pred": pred_c[f],
            "excess": exc, "one_best_combo": best,
        })

    return {
        "exact_rate_credit": round(len(exact_c) / len(funcs), 4),
        "exact_rate_nocredit": round(len(exact_0) / len(funcs), 4),
        "exact_count_credit": len(exact_c),
        "exact_count_nocredit": len(exact_0),
        "mismatch_count": len(mism),
        "mean_excess": round(float(np.mean([e for e, _ in mism]))
                             if mism else 0.0, 4),
        "max_excess": mism[0][0] if mism else 0,
        "top_mismatches": top_examples,
        "passes_credit": passes_c, "passes_nocredit": passes_0,
    }


def splice(f, g, oi, res3, w3):
    """Build witness(f) + witness(g) + combine gate, dedupe gates by truth
    table. Returns (size, common, truth_table)."""
    FULL = res3["FULL"]
    bf3 = res3["base"]
    wf, wg = w3[f], w3[g]
    node_of = {bf3[i]: i for i in range(res3["n"])}
    gates = []
    node_funcs = list(bf3)
    common = 0
    for w in (wf, wg):
        nf = w["node_funcs"]
        for t, (woi, wa, wb) in enumerate(w["gates"]):
            fn = nf[res3["n"] + t]
            if fn in node_of:
                common += 1
                continue
            a = node_of[nf[wa]]
            bn = nf[wb] if wb is not None else None
            b = node_of[bn] if bn is not None else None
            node_of[fn] = res3["n"] + len(gates)
            node_funcs.append(fn)
            gates.append((woi, a, b))
    outa = node_of[wf["node_funcs"][wf["out"]]]
    outb = node_of[wg["node_funcs"][wg["out"]]]
    expected = apply_op(oi, f, g, FULL)
    node_funcs.append(expected)
    gates.append((oi, outa, outb))
    size = len(gates)
    # evaluate
    vals = list(node_funcs)
    for t, (goi, a, b) in enumerate(gates):
        va = vals[a]
        if goi == OP_NOT:
            r = va ^ FULL
        else:
            vb = vals[b]
            r = va & vb if goi == OP_AND else (
                va | vb if goi == OP_OR else va ^ vb)
        vals.append(r)
    tt = vals[res3["n"] + size - 1]
    return size, common, tt, expected


def d3_splices(res3, brute, w3):
    funcs = sorted(brute)
    per_op = {name: {"splices": 0, "exact": 0, "excess_sum": 0,
                     "excess_max": 0, "tt_fail": 0, "common_hist": {}}
              for name in ("AND", "OR", "XOR")}
    t0 = time.time()
    guard = False
    for i, f in enumerate(funcs):
        for g in funcs[i:]:
            for oi, name in ((OP_AND, "AND"), (OP_OR, "OR"),
                             (OP_XOR, "XOR")):
                size, common, tt, expected = splice(f, g, oi, res3, w3)
                st = per_op[name]
                st["splices"] += 1
                ok_tt = (tt == expected)
                if not ok_tt:
                    st["tt_fail"] += 1
                check("D3 splice tt %s(%s,%s)" % (name, hex(f), hex(g)),
                      ok_tt, "tt mismatch")
                exp_size = w3[f]["size"] + w3[g]["size"] + 1 - common
                check("D3 splice size %s(%s,%s)" % (name, hex(f), hex(g)),
                      size == exp_size, "size %d pred %d" % (size, exp_size))
                if size > 4096:
                    guard = True
                    continue
                st["exact"] += int(size == brute[expected])
                ex = size - brute[expected]
                st["excess_sum"] += ex
                st["excess_max"] = max(st["excess_max"], ex)
                hk = min(common, 4)
                st["common_hist"][hk] = \
                    st["common_hist"].get(hk, [0, 0])
                st["common_hist"][hk][0] += 1
                st["common_hist"][hk][1] += ex
            if time.time() - t0 > 150.0:
                print("    [D3] time guard hit at f=%s; sampling stopped"
                      % hex(f), flush=True)
                break
        else:
            continue
        break
    for name, st in per_op.items():
        n = st["splices"]
        st["exact_rate"] = round(st["exact"] / max(1, n), 4)
        st["mean_excess"] = round(st["excess_sum"] / max(1, n), 4)
        hist = {}
        for hk, (cnt, exs) in st["common_hist"].items():
            hist[hk] = {"pairs": cnt,
                        "mean_excess": round(exs / max(1, cnt), 4)}
        st["common_hist"] = hist
    check("D3 completed without size blowup", not guard, "")
    return per_op


def d4_signature_algebra(lib, FULL3):
    """Compose chain A into chain B's bottom at the reduced-signature level
    (sides opaque): the short-circuit algebra of the composition."""
    promoted = [e for e in lib.values() if e["distinct_circuits"] >= 2]
    if len(promoted) > 260:
        promoted = sorted(promoted,
                          key=lambda e: -e["distinct_circuits"])[:260]
    VERDICT_INIT = {"S": INIT_X, "Sn": INIT_XN,
                    "F0": INIT_C0, "F1": INIT_C1}
    outcomes = {}
    additive = 0
    folded = 0
    shortened = 0
    total = 0
    for ea in promoted:
        keptA = list(ea["kept"])
        vA = ea["verdict"]
        la = len(keptA)
        for eb in promoted:
            keptB = list(eb["kept"])
            vB = eb["verdict"]
            lb = len(keptB)
            if vA in ("F0", "F1"):
                seq = [(o, OPAQUE) for o in keptB]
                init = VERDICT_INIT[vA]
            else:
                seq = ([(o, OPAQUE) for o in keptB]
                       + [(o, OPAQUE) for o in keptA])
                init = VERDICT_INIT[vA]
            kept, v = simulate_chain(seq, init, FULL3)
            total += 1
            bottomB = OP_NAMES[keptB[-1]] if keptB else "wire"
            key = (vA, bottomB)
            d = outcomes.setdefault(key, {"n": 0, "additive": 0,
                                          "folded": 0, "shortened": 0})
            d["n"] += 1
            if v in ("F0", "F1"):
                folded += 1
                d["folded"] += 1
            elif len(kept) == la + lb:
                additive += 1
                d["additive"] += 1
            else:
                shortened += 1
                d["shortened"] += 1
                check("D4 composed chain never grows",
                      len(kept) < la + lb,
                      "composed len %d vs %d" % (len(kept), la + lb))
    return {
        "pairs_composed": total, "additive": additive, "folded": folded,
        "shortened": shortened,
        "outcome_matrix": {("%s->%s" % k): v for k, v in outcomes.items()},
    }


# ==============================================================================
# 6. MAIN
# ==============================================================================

def phase_enumerate(n, label, max_depth, state_cap, deadline, use_mask):
    print("\n" + "=" * 78, flush=True)
    print("PHASE: the %s gate-budget enumeration (exact, adaptive caps)"
          % label, flush=True)
    print("=" * 78, flush=True)
    res = enumerate_circuits(n, max_depth=max_depth, state_cap=state_cap,
                             slice_deadline=deadline, use_mask=use_mask,
                             label=label)
    sizes = {}
    for f, s in res["min_size"].items():
        sizes[s] = sizes.get(s, 0) + 1
    print("    size histogram (min gates -> #functions): %s"
          % ", ".join("%d:%d" % (s, c) for s, c in sorted(sizes.items())),
      flush=True)
    return res


def main():
    print("=" * 78, flush=True)
    print("THE COMPOSITION-LIBRARY — BUILT AND VALIDATED [HYPOTHESIS]", flush=True)
    print("run-274's proposal instrumented per run-275's design. Toy range n in")
    print("{3,4,5}, basis {AND,OR,NOT,XOR}, constants NOT free. NOT a proof;")
    print("no P vs NP claim. KRW shadow named in the header. Circle unchanged.")
    print("=" * 78, flush=True)

    # ---- the three enumerations --------------------------------------------
    res3 = phase_enumerate(3, "n=3", max_depth=10, state_cap=20_000_000,
                           deadline=T_START + 11.0 * 60, use_mask=True)
    res4 = phase_enumerate(4, "n=4", max_depth=6, state_cap=1_600_000,
                           deadline=T_START + 18.0 * 60, use_mask=False)
    res5 = phase_enumerate(5, "n=5", max_depth=5, state_cap=1_000_000,
                           deadline=T_START + 21.5 * 60, use_mask=False)

    # ---- witnesses + self-check --------------------------------------------
    print("\n" + "=" * 78, flush=True)
    print("PHASE: witnesses, chain-decomposition, the tally-and-promote library",
          flush=True)
    print("=" * 78, flush=True)
    witnesses_by_n = {}
    total_witness_fail = 0
    for res in (res3, res4, res5):
        wmap = {}
        FULL = res["FULL"]
        for f in res["min_size"]:
            w = build_witness(f, res)
            if eval_witness(w, FULL) != f:
                total_witness_fail += 1
            wmap[f] = w
        witnesses_by_n[res["n"]] = wmap
        print("    n=%d: %d witness circuits rebuilt, %d eval mismatches"
              % (res["n"], len(wmap), total_witness_fail), flush=True)
    check("witness truth tables", total_witness_fail == 0,
          "%d eval mismatches" % total_witness_fail)

    lib = build_library(witnesses_by_n)
    promoted = [e for e in lib.values() if e["distinct_circuits"] >= 2]
    print("    library: %d distinct chain-signatures seen; %d promoted "
          "(in >= 2 distinct circuits); %d chain instances tallied"
          % (len(lib), len(promoted),
             sum(e["instances"] for e in lib.values())), flush=True)

    # ---- D-tests on the n=3 ground ------------------------------------------
    print("\n" + "=" * 78, flush=True)
    print("PHASE: the composition-arithmetic tests (n=3 ground, 256 functions)",
          flush=True)
    print("=" * 78, flush=True)
    brute = res3["min_size"]
    complete3 = len(brute) == res3["total_funcs"]
    print("    n=3 ground complete: %s (%d/256 functions catalogued)"
          % (complete3, len(brute)), flush=True)
    if not complete3:
        print("    [!] the n=3 ground did NOT complete; all rates below are "
              "over the covered subset only", flush=True)

    w3 = witnesses_by_n[3]
    res3["node_gate_funcs"] = {}
    for f, w in w3.items():
        res3["node_gate_funcs"][f] = w["node_funcs"][3:]

    if not complete3:
        print("    [!] D1-D4 SKIPPED: the composition tests require the "
              "complete n=3 ground", flush=True)
        d1 = d2 = d3 = d4 = None
    else:
        d1 = d1_subadditivity(res3, brute, w3)
        d2 = d2_prediction(res3, brute, w3)
        d3 = d3_splices(res3, brute, w3)
        d4 = d4_signature_algebra(lib, res3["FULL"])

    # ---- the report ----------------------------------------------------------
    print("\n" + "=" * 78, flush=True)
    print("THE REPORT", flush=True)
    print("=" * 78, flush=True)

    print("\n--- 1. THE BRUTE-FORCE GROUND (exact, level-synchronized BFS) ---",
          flush=True)
    for res, label in ((res3, "n=3"), (res4, "n=4"), (res5, "n=5")):
        cov = len(res["min_size"])
        print("  %s: stop=%s, covered %d/%d functions (%s), layers to depth %d"
              % (label, res["stop"], cov, res["total_funcs"],
                 ("%.3g%%" % (100.0 * cov / res["total_funcs"]))
                 if res["total_funcs"] > 1000 else "100%",
                 max((L["depth"] for L in res["layers"]), default=0)),
          flush=True)
    print("  the toy-wall visible: the n=4/n=5 coverage is the budget's edge,"
          "\n  exactly as the census records (catalogs complete only at n=4, "
          "with far deeper\n  search than this run's slice allows).",
          flush=True)

    print("\n--- 2. THE LIBRARY (tally-and-promote) ---", flush=True)
    print("  distinct signatures: %d | promoted (>=2 circuits): %d"
          % (len(lib), len(promoted)), flush=True)
    verdict_dist = {}
    for e in lib.values():
        verdict_dist[e["verdict"]] = verdict_dist.get(e["verdict"], 0) + 1
    print("  verdict distribution over distinct signatures: %s"
          % ", ".join("%s:%d" % kv for kv in sorted(verdict_dist.items())),
          flush=True)
    inst_verdict = {}
    for e in lib.values():
        inst_verdict[e["verdict"]] = \
            inst_verdict.get(e["verdict"], 0) + e["instances"]
    print("  verdict distribution over chain instances: %s"
          % ", ".join("%s:%d" % kv for kv in sorted(inst_verdict.items())),
          flush=True)
    fold_inst = sum(v for k, v in inst_verdict.items() if k in ("F0", "F1"))
    tot_inst = sum(inst_verdict.values())
    print("  constant-folding pressure: %d/%d instances (%.3f%%) fold to a "
          "constant" % (fold_inst, tot_inst,
                        100.0 * fold_inst / max(1, tot_inst)), flush=True)
    top = sorted(lib.values(), key=lambda e: -e["distinct_circuits"])[:12]
    print("  top signatures by distinct circuits:", flush=True)
    for e in top:
        body = ">".join(OP_NAMES[o] for o in e["kept"]) if e["kept"] else "-"
        sig = body + "|" + e["verdict"]
        print("    %-22s circuits %5d  instances %6d  raw-depth mean %.2f  "
              "reduced mean %.2f  gates A/O/X %d/%d/%d  input-only %.2f"
              % (sig, e["distinct_circuits"], e["instances"],
                 e["raw_len_sum"] / e["instances"],
                 e["red_len_sum"] / e["instances"],
                 e["gate_counts"][0], e["gate_counts"][1],
                 e["gate_counts"][2],
                 e["input_side_chains"] / e["instances"]), flush=True)
    # the minimality lemma's empirical form (R4)
    ev = {}
    for e in lib.values():
        for k, c in e["side_events"].items():
            ev[k] = ev.get(k, 0) + c
    print("  R4 minimality-lemma check (const-side events over ALL chains): "
          "%s" % (", ".join("%s=%d" % kv for kv in sorted(ev.items()))
                  if ev else "none"), flush=True)
    absorbing = ev.get("AND-with-0", 0) + ev.get("OR-with-1", 0)
    neutral = (ev.get("AND-with-1", 0) + ev.get("OR-with-0", 0)
               + ev.get("XOR-with-0", 0))
    negators = ev.get("XOR-with-1", 0)
    check("R4 zero absorbing const-sides", absorbing == 0,
          "%d events" % absorbing)
    check("R4 zero neutral const-sides", neutral == 0,
          "%d events" % neutral)
    check("R4 negators present", negators > 0, "%d events" % negators)

    print("\n--- 3. THE COMPOSITION-ARITHMETIC (D1 subadditivity sweep) ---",
          flush=True)
    if d1 is None:
        print("  SKIPPED (incomplete n=3 ground)", flush=True)
    else:
        for name, st in d1.items():
            print("  %s: %d pairs | sum-tight %d (%.1f%%) | "
                  "STRICTLY compressed %d (%.1f%%) | nontrivial-pair strict "
                  "rate %.1f%% | compression factor mean %.3f max %.3f"
                  % (name, st["pairs"], st["exact_sum_tight"],
                     100 * st["exact_rate"], st["strict_compression"],
                     100 * st["strict_rate"],
                     100 * st["nontrivial_strict_rate"],
                     st["compression_factor_mean"],
                     st["compression_factor_max"]), flush=True)

    print("\n--- 4. THE VALIDATION (D2: the library's prediction vs brute) ---",
          flush=True)
    if d2 is None:
        print("  SKIPPED (incomplete n=3 ground)", flush=True)
        delta = 0.0
        r = 0.0
    else:
        print("  prediction = composition arithmetic only (combine smaller "
              "functions,\n  sharing-credit = witness gates the splice dedupes,"
              " NOT as unary compose):", flush=True)
        print("    with sharing credit : exact %d/256, rate %.1f%% | mean "
              "excess %.3f | max excess %d"
              % (d2["exact_count_credit"], 100 * d2["exact_rate_credit"],
                 d2["mean_excess"], d2["max_excess"]), flush=True)
        print("    without credit      : exact %d/256, rate %.1f%%"
              % (d2["exact_count_nocredit"], 100 * d2["exact_rate_nocredit"]),
              flush=True)
        delta = d2["exact_rate_credit"] - d2["exact_rate_nocredit"]
        print("    sharing delta: %+.1f pp" % (100 * delta), flush=True)
        if d2["mismatch_count"]:
            print("  mismatches (pred > brute), top by excess:", flush=True)
            for m in d2["top_mismatches"]:
                print("    f=%s brute=%d pred=%d excess=%d via %s"
                      % (m["func"], m["brute"], m["pred"], m["excess"],
                         m["one_best_combo"]), flush=True)
        r = d2["exact_rate_credit"]

    print("\n--- 5. THE CONCRETE SPLICES (D3: the arithmetic, realized) ---",
          flush=True)
    if d3 is None:
        print("  SKIPPED (incomplete n=3 ground)", flush=True)
    else:
        for name, st in d3.items():
            hist = "  ".join("common=%d: pairs %d, mean excess %.3f"
                             % (hk, v["pairs"], v["mean_excess"])
                             for hk, v in sorted(st["common_hist"].items()))
            print("  %s: %d splices | splice==brute optimum %d (%.1f%%) | "
                  "mean excess %.3f max %d | tt fails %d"
                  % (name, st["splices"], st["exact"],
                     100 * st["exact_rate"], st["mean_excess"],
                     st["excess_max"], st["tt_fail"]), flush=True)
            print("      %s" % hist, flush=True)

    print("\n--- 6. THE SIGNATURE-LEVEL ALGEBRA (D4: chain A into chain B) ---",
          flush=True)
    if d4 is None:
        print("  SKIPPED (incomplete n=3 ground)", flush=True)
    else:
        print("  composed pairs %d | additive %d (%.1f%%) | folded %d (%.1f%%)"
              " | shortened %d (%.1f%%)"
              % (d4["pairs_composed"],
                 d4["additive"],
                 100.0 * d4["additive"] / d4["pairs_composed"],
                 d4["folded"], 100.0 * d4["folded"] / d4["pairs_composed"],
                 d4["shortened"],
                 100.0 * d4["shortened"] / d4["pairs_composed"]), flush=True)
        interesting = sorted(d4["outcome_matrix"].items(),
                             key=lambda kv: -kv[1]["folded"])[:8]
        print("  the fold-collapse cells (verdictA -> bottomB):", flush=True)
        for k, v in interesting:
            if v["folded"]:
                print("    %-14s n %6d | folded %d | additive %d | shortened %d"
                      % (k, v["n"], v["folded"], v["additive"],
                         v["shortened"]), flush=True)

    # ---- pre-declared verdicts ----------------------------------------------
    print("\n--- 7. THE VERDICTS (pre-declared rules) ---", flush=True)
    r = d2["exact_rate_credit"]
    if r >= 0.95:
        v1 = "COMPOSITION-EXACT at the n=3 ground"
    elif r >= 0.70:
        v1 = "TIGHT-WITH-MISMATCHES"
    else:
        v1 = "LOOSE"
    print("  R1 VALIDATION-EXACT: rate %.1f%% -> %s" % (100 * r, v1),
          flush=True)
    if delta > 0:
        v2 = "SHARING-BUYS-EXACTNESS"
    elif delta == 0:
        v2 = "NO-MEASURABLE-SHARING-VALUE"
    else:
        v2 = "SELF-CHECK FAILURE (negative delta)"
    print("  R2 SHARING-VALUE: delta %+.1f pp -> %s" % (100 * delta, v2),
          flush=True)
    print("  R3 SUBADDITIVITY: %s (see D1 assert results)"
          % ("HELD" if SELF_CHECKS["failed"] == 0 else "SEE FAILURES"),
          flush=True)
    print("  R4 MINIMALITY-LEMMA: absorbing=%d neutral=%d negators=%d -> %s"
          % (absorbing, neutral, negators,
             "CONFIRMED" if (absorbing == 0 and neutral == 0 and negators > 0)
             else "VIOLATED"), flush=True)

    print("\n--- 8. SELF-CHECKS ---", flush=True)
    print("  passed %d, failed %d"
          % (SELF_CHECKS["passed"], SELF_CHECKS["failed"]), flush=True)
    for line in SELF_CHECK_LOG[:10]:
        print("    FAIL: %s" % line, flush=True)

    print("\n--- 9. HONEST ASSESSMENT (the toy-ground's own read) ---",
          flush=True)
    print("  - This is the Substrate-Invariance layer-3 test's third-substrate")
    print("    data-generator (run-275 item (i)), NOT a proof and NOT a result.")
    print("  - The KRW shadow: the composition-arithmetic instrumented here is")
    print("    the toy SIZE-arithmetic at n=3 with free reuse; the KRW")
    print("    composition conjecture is a DEPTH recursion for g(h(x),x'). A")
    print("    tight D2 match certifies the library's bookkeeping at toy scale,")
    print("    nothing about the conjecture or any asymptotic claim.")
    print("  - The n=4/n=5 coverage edges are the census's toy-wall (catalogs")
    print("    complete only at n=4) re-measured under this run's 30-minute")
    print("    budget: the circuit instrument's calibration ground is tiny.")
    print("  - R4's lemma (if confirmed) is a real toy-theorem: over this basis")
    print("    minimal circuits are already fold-free, so the short-circuit")
    print("    machinery's value must live in the COMPOSITION process (D4),")
    print("    exactly where run-274 placed it.")
    print("  - No P vs NP claim. Circle unchanged.", flush=True)

    print("\nTOTAL RUNTIME: %.1f s (budget 1800 s)" % (time.time() - T_START),
          flush=True)
    return 0



if __name__ == "__main__":
    sys.exit(main())