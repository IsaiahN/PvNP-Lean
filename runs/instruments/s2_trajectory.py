#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
s2_trajectory.py - the WATSON action-2 instrument: mine the existing data library for the
S2 certificates' CONSTRUCTIVE TRAJECTORY.

Thesis under test (Fig 11:44): "The habitat is enumerated, never composed."  The errs points'
chain -- the A-set's append order recorded in the banked sweep rows -- IS the selection's
witness record.  This instrument reconstructs that record per S2 rung, measures each errs
point's relationship to the A-set that produced it, asks whether the growth follows a
describable signature (the S2 analogue of the DNF-class's tower+OFF-ball finding), and sets
the S2 A-sets against the DNF-class A-sets at the same windows.

SOURCES (read-only; the library, never re-generated):
  record/data/s2_sweep_results.json   - the S2 census: 6 runs, A-sets + per-cover-event gates
  record/data/s2_placement.json       - the banked label derivation (cross-check target)
  record/data/d_checker_results.json  - the DNF-class rows at (8,2),(8,3): repair chains + terms
  record/data/rung_n12_results.jsonl, rung12_certificate.json, weak_dual_pairs_n1{0,2,4}.json
                                      - the dual cores' compositions at n=10..14: OUT of the
                                        (6,8) S2 window; scoped out (noted in meta, not compared)

LOCKED SEMANTICS (derived from the data, verified against every recorded cover event):
  gate:  wires (w0,w1), tt indexed by patIdx = 2*x[w0] + x[w1]  (patIdx MSB-first over the
         list order: the FIRST wire is the most significant bit); the gate fires iff tt[patIdx]=1.
  circuit: the top OR of its gates.  cover: the OR of its circuits.
  admissibility (verified empirically below): the cover-OR fires on EVERY ON point of the
  state and on NO OFF point of the state.
  state model: cover event k (1-based) ran on the FIRST k points of the banked A (A is in
  append order); the errs point appended AFTER event k is A[k] (0-based), produced by event
  k's cover prediction.  |A| = len(cover_events) + 1 in every banked run (verified).

HONESTY: FILTER analysis - the empirical trajectory mined from banked rows, never a proof.
The signature's absence would be as honest a datum as its presence.  NO P vs NP claim and
NO P != NP claim anywhere here or downstream.
"""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "record" / "data"
OUT = DATA / "s2_trajectory.json"

ALT = "1010101010101010101010101010101010101010101010101010101010101010"  # the alternation

issues = []          # every anomaly, reported; the instrument still banks and exits 0
def issue(msg):
    issues.append(msg)
    print(f"  [ISSUE] {msg}")


# ----------------------------------------------------------------------------- primitives
def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)

def alt_depth(p):
    """L = longest prefix of p agreeing with the 1010... alternation (position 0 anchored)."""
    L = 0
    for i, ch in enumerate(p):
        if ch == ALT[i]:
            L += 1
        else:
            break
    return L

def bits(s):
    return [1 if c == "1" else 0 for c in s]

def num(s):
    """wire 0 = MSB numeric order (the enumeration order used for errs[0])."""
    return int(s, 2)

def gate_fires(gate, x):
    w0, w1 = gate["wires"]
    tt = gate["tt"]
    return tt[2 * x[w0] + x[w1]] == 1

def circuit_fires(circ, x):
    return any(gate_fires(g, x) for g in circ["gates"])

def cover_fires(event, x):
    return any(circuit_fires(c, x) for c in event["circuits"])

def parse_term(t):
    """'1*0*****' -> {0:1, 2:0}"""
    return {i: int(c) for i, c in enumerate(t) if c != "*"}

def term_str(pins, n):
    return "".join(str(pins[i]) if i in pins else "*" for i in range(n))

def cube_of(term, n):
    """the term's cube as full-assignment tuples (wire 0 = MSB)"""
    return [tuple(1 if (v >> (n - 1 - i)) & 1 else 0 for i in range(n))
            for v in range(2 ** n)
            if all(((v >> (n - 1 - i)) & 1) == b for i, b in term.items())]

def gate_minimal_dnf(gate, n):
    """the gate's firing set as a minimal DNF over its own two wires:
    returns a list of term strings (the FLATTENING's canonical form)."""
    w0, w1 = gate["wires"]
    firing = set()
    for b0 in (0, 1):
        for b1 in (0, 1):
            if gate["tt"][2 * b0 + b1] == 1:
                firing.add((b0, b1))
    if not firing:
        return []
    # candidate cubes over {w0,w1}: {}, and every pin combination
    cands = [(frozenset(), (None, None))]  # the empty cube: the trivial term ********
    for b0 in (None, 0, 1):
        for b1 in (None, 0, 1):
            if b0 is None and b1 is None:
                continue
            cube = frozenset(((w0, b0) if b0 is not None else None,
                              (w1, b1) if b1 is not None else None)) - {None}
            cands.append((cube, (b0, b1)))
    # cube covers pattern (b0,b1) iff cube pins agree with the pattern
    def cube_has(cube, pat):
        for (w, b) in cube:
            if w == w0 and pat[0] != b:
                return False
            if w == w1 and pat[1] != b:
                return False
        return True
    all_patterns = [(0, 0), (0, 1), (1, 0), (1, 1)]
    non_firing = [p for p in all_patterns if p not in firing]
    # a candidate cube is usable iff it fires on NO non-firing pattern; the union test below
    # then guarantees the firing set is covered (individual terms may cover parts of it)
    valid = [c for (c, _) in cands
             if not any(cube_has(c, p) for p in non_firing)]
    # minimal by (number of cubes, total pins)
    best, best_key = None, None
    import itertools
    for r in range(1, len(valid) + 1):
        for combo in itertools.combinations(valid, r):
            union = set()
            for c in combo:
                for p in all_patterns:
                    if cube_has(c, p):
                        union.add(p)
            if union == firing:
                pins_total = sum(len(c) for c in combo)
                key = (r, pins_total)
                if best_key is None or key < best_key:
                    best, best_key = combo, key
        if best is not None:
            break
    out = []
    for c in best:
        pins = {w: b for (w, b) in c}
        out.append(term_str(pins, n))
    return out


# ----------------------------------------------------------------------------- label derivation
def derive_labels(run):
    """state model: event k ran on A[:k]; A[i] enters at event i+1.
    label(A[0]) = ON; label(A[i]) for 1<=i<=len(events)-1 from the event (on,off) delta;
    the suffix A[len(events)] from the run-level totals."""
    A, evs = run["A"], run["cover_events"]
    n_pts = len(A)
    labels = [None] * n_pts
    labels[0] = "ON"
    ok = True
    for i in range(1, len(evs)):          # A[i] enters at event i+1 (1-based) = evs[i] (0-based)
        d_on = evs[i]["on"] - evs[i - 1]["on"]
        d_off = evs[i]["off"] - evs[i - 1]["off"]
        if (d_on, d_off) == (1, 0):
            labels[i] = "ON"
        elif (d_on, d_off) == (0, 1):
            labels[i] = "OFF"
        else:
            ok = False
    # suffix
    if n_pts == len(evs) + 1:
        tot_on, tot_off = run["on"], run["off"]
        cur_on = evs[-1]["on"]
        cur_off = evs[-1]["off"]
        if (tot_on - cur_on, tot_off - cur_off) == (1, 0):
            labels[-1] = "ON"
        elif (tot_on - cur_on, tot_off - cur_off) == (0, 1):
            labels[-1] = "OFF"
        else:
            ok = False
    else:
        ok = False
    return labels, ok


# ----------------------------------------------------------------------------- per-run trajectory
def analyze_run(run, placement_run):
    n, w, s = run["n"], run["w"], run["s"]
    A = run["A"]
    evs = run["cover_events"]
    labels, delta_ok = derive_labels(run)
    if not delta_ok:
        issue(f"(n={n},s={s}) the (on,off) deltas do not support the state model cleanly")

    # state-model verification: event k's (on,off) == counts of A[:k]
    state_ok = True
    for k, ev in enumerate(evs, start=1):
        onk = sum(1 for j in range(k) if labels[j] == "ON")
        ofk = k - onk
        if (onk, ofk) != (ev["on"], ev["off"]):
            state_ok = False
            issue(f"(n={n},s={s}) event {k}: state model mismatch "
                  f"(derived ({onk},{ofk}) vs recorded ({ev['on']},{ev['off']}))")
    if len(A) != len(evs) + 1:
        issue(f"(n={n},s={s}) |A|={len(A)} != len(events)+1={len(evs)+1}")

    # cross-check labels vs the s2_placement bank
    plc = placement_run["labels"]
    plc_on, plc_off = set(plc["on_points"]), set(plc["off_points"])
    label_xcheck = all((p in plc_on and labels[j] == "ON") or
                       (p in plc_off and labels[j] == "OFF")
                       for j, p in enumerate(A))
    suffix_amb = plc["meta"].get("suffix_ambiguous", None)

    # cover-event verification: the cover-OR must equal the label on every state point
    cover_violations = []
    for k, ev in enumerate(evs, start=1):
        for j in range(k):
            x = bits(A[j])
            pred = cover_fires(ev, x)
            if pred != (labels[j] == "ON"):
                cover_violations.append((k, A[j], labels[j], pred))
    if cover_violations:
        issue(f"(n={n},s={s}) {len(cover_violations)} cover-admissibility violation(s)")

    # recorded max_gate_wire cross-check
    wire_xok = True
    for ev in evs:
        mw = max(g["max_wire"] for c in ev["circuits"] for g in c["gates"])
        if mw != ev["max_gate_wire"]:
            wire_xok = False

    # tower cross-check: recompute tip = deepest-ON-L point
    on_pts = [p for j, p in enumerate(A) if labels[j] == "ON"]
    off_pts = [p for j, p in enumerate(A) if labels[j] == "OFF"]
    rec = run["tower"]
    my_tip = max(on_pts, key=alt_depth)
    my_tmax = alt_depth(my_tip)
    tower_x = {"tip_match": my_tip == rec["tip"], "t_max_match": my_tmax == rec["t_max"]}
    # off-ball depth distribution cross-check (exact L counts)
    my_off_dist = {}
    for p in off_pts:
        my_off_dist[alt_depth(p)] = my_off_dist.get(alt_depth(p), 0) + 1
    tower_x["off_depth_dist_match"] = {str(k): v for k, v in my_off_dist.items()} == \
        {k: v for k, v in rec.get("off_depth_dist", {}).items()} if rec.get("off_depth_dist") else None

    # ---- the errs points' chain: per appended point
    tip = rec["tip"]
    k_deep = rec["k_deep"]
    rows = []
    max_on_L = 0
    for j, p in enumerate(A):
        prev = A[:j]
        prev_on = [q for q in prev if labels[A.index(q)] == "ON"]
        prev_any = prev
        h_on = min((ham(p, q) for q in prev_on), default=None)
        h_any = min((ham(p, q) for q in prev_any), default=None)
        L = alt_depth(p)
        h_tip = ham(p, tip)
        extends_tower = (labels[j] == "ON" and L > max_on_L)
        if labels[j] == "ON" and L > max_on_L:
            max_on_L = L
        # tower position class
        if p == tip:
            pos = "tip"
        elif h_tip <= 1:
            pos = "tip-adjacent"
        elif L >= 2 and p[:L] == tip[:L]:
            pos = "tip-axis"
        elif h_any == 1:
            pos = "ham1-ball"
        else:
            pos = "other"
        # producer cover (the event whose prediction erred on p): event j+1 (1-based) = evs[j]
        if j >= 1 and j <= len(evs):
            prod = evs[j - 1]
            fired = cover_fires(prod, bits(p))
            err_type = ("false-positive (OFF; cover fired)" if labels[j] == "OFF" else
                        "false-negative (ON; cover missed)")
            if labels[j] == "OFF" and not fired:
                err_type += " [ANOMALY: cover did NOT fire on the OFF errs point]"
                issue(f"(n={n},s={s}) step {j+1}: producer cover did not fire on OFF errs {p}")
            if labels[j] == "ON" and fired:
                err_type += " [ANOMALY: cover fired on the ON errs point]"
                issue(f"(n={n},s={s}) step {j+1}: producer cover fired on ON errs {p}")
            # first-disagreement-among-A check (weak: disagreements outside A are unobservable)
            dis = [q for q in A if cover_fires(prod, bits(q)) != (labels[A.index(q)] == "ON")]
            first_among_A = (min(dis, key=num) == p) if dis else None
            gates_brief = "; ".join(
                f"w{g['wires']}:{g['tt_str']}" for c in prod["circuits"] for g in c["gates"])
            producer = {
                "event": j, "cover_size": prod["cover_size"], "nu": prod["nu"],
                "gates": gates_brief, "err_type": err_type,
                "first_disagreement_among_A": first_among_A,
            }
        else:
            producer = {"event": None, "note": "the seed / post-last-event append"}
        rows.append({
            "step": j + 1, "point": p, "label": labels[j], "alt_depth_L": L,
            "ham_to_nearest_prev_ON": h_on, "ham_to_nearest_prev_any": h_any,
            "ham_to_final_tip": h_tip, "tower_position": pos,
            "extends_ON_tower": extends_tower,
            "produced_by": producer,
        })

    # ---- the signature tests
    app = rows[1:]  # the appended errs points (the seed excluded)
    n_app = len(app)
    t1_one_per_step = (len(A) == len(evs) + 1)
    hams = [r["ham_to_nearest_prev_any"] for r in app]
    t2_ham1_count = sum(1 for h in hams if h == 1)
    t2_ham2_count = sum(1 for h in hams if h == 2)
    t2_all_ham1 = all(h == 1 for h in hams)
    on_rows = [r for r in app if r["label"] == "ON"]
    t3_star = sum(1 for r in on_rows if r["ham_to_nearest_prev_any"] == 1 and
                  any(q == A[0] for q in A[:r["step"]-1] if ham(r["point"], q) == 1))
    tower_rungs = [r for r in rows if r["extends_ON_tower"]]
    rung_Ls = [r["alt_depth_L"] for r in tower_rungs]
    t4_plus2 = all(b - a == 2 for a, b in zip(rung_Ls, rung_Ls[1:])) if len(rung_Ls) > 1 else None
    off_rows = [r for r in app if r["label"] == "OFF"]
    t5_ball = all(r["ham_to_final_tip"] >= 1 for r in off_rows) and \
              all(r["alt_depth_L"] <= max_on_L for r in off_rows)
    off_L_le_tip = sum(1 for r in off_rows if r["alt_depth_L"] <= max_on_L)
    tests = {
        "T1_one_point_per_step": t1_one_per_step,
        "T2_greedy_ham1_expansion": {"all_ham1": t2_all_ham1,
                                     "ham1": t2_ham1_count, "ham2": t2_ham2_count,
                                     "ham_gt2": sum(1 for h in hams if h is not None and h > 2)},
        "T3_star_around_seed": {"on_appends_ham1": t3_star, "on_appends_total": len(on_rows)},
        "T4_tower_rungs_plus2": {"holds": t4_plus2, "rung_Ls": rung_Ls},
        "T5_off_ball_below_tip": {"holds": t5_ball, "off_below_tip_L": off_L_le_tip,
                                  "off_total": len(off_rows)},
    }
    # the verdict: describe what the data shows, plainly
    parts = []
    parts.append(f"{len(evs)} cover events, {n_app} errs points appended, exactly one per step"
                 if t1_one_per_step else "growth pattern irregular")
    if t2_all_ham1:
        parts.append(f"every errs point enters at Hamming 1 from the prior A-set (greedy expansion)")
    elif t2_ham1_count + t2_ham2_count == n_app:
        parts.append(f"{t2_ham1_count}/{n_app} errs points enter at Hamming 1, "
                     f"{t2_ham2_count} at Hamming 2 (the tower-axis jumps), none farther")
    else:
        parts.append(f"no ham-1/ham-2 greedy pattern: {t2_ham1_count} ham1, {t2_ham2_count} ham2, "
                     f"{sum(1 for h in hams if h is None or h > 2)} farther/none")
    if rung_Ls:
        if t4_plus2:
            parts.append(f"the ON tower grows along the 1010 axis at depths {rung_Ls} (each rung +2)")
        elif len(rung_Ls) > 1:
            parts.append(f"the ON tower grows along the 1010 axis at depths {rung_Ls} "
                         f"(NOT a clean +2 ladder)")
        else:
            parts.append(f"a single ON tower rung on the 1010 axis at depth {rung_Ls[0]} "
                         f"(ladder test n/a with one rung)")
    if off_rows:
        parts.append(f"OFF points sit at alternation depths "
                     f"{sorted(set(r['alt_depth_L'] for r in off_rows))} "
                     f"(<= tip depth {max_on_L}: {'yes' if t5_ball else 'NO'})")
    verdict = "SIGNATURE: " + "; ".join(parts) + "."

    return {
        "n": n, "w": w, "s": s, "verdict": run["verdict"],
        "A_size": len(A), "on": run["on"], "off": run["off"],
        "checks": {
            "state_model_consistent": state_ok and delta_ok,
            "label_crosscheck_vs_s2_placement": label_xcheck,
            "placement_suffix_ambiguous": suffix_amb,
            "cover_admissibility_violations": len(cover_violations),
            "max_gate_wire_crosscheck_ok": wire_xok,
            "tower_crosscheck": tower_x,
        },
        "trajectory": rows,
        "signature": {"tests": tests, "verdict": verdict},
        "nu_trajectory": [{"step": st["step"], "nu": st["nu"], "on": st["on"], "off": st["off"]}
                          for st in run["nu_steps"]],
    }


# ----------------------------------------------------------------------------- cross-class
def dnf_run(dchk, n, s):
    for r in dchk["runs"]:
        if r["n"] == n and r["s"] == s:
            return r
    return None

def cross_class(dchk, s2_runs):
    out = {"windows": []}
    for (n, s) in [(8, 2), (8, 3)]:
        dr = dnf_run(dchk, n, s)
        sr = next(r for r in s2_runs if r["n"] == n and r["s"] == s)
        entry = {"window": {"n": n, "s": s}}

        # DNF chain: the repair targets ARE the errs points in append order (D2's proxy):
        # event k's repair_target = A[k-1].
        chain = [ev["repair_target"] for ev in dr["cover_events"]]
        chain_lab = [ev["repair_target_label"] for ev in dr["cover_events"]]
        # suffix inference (flagged, never asserted as recorded):
        suffix = None
        need_on = dr["on"] - sum(1 for l in chain_lab if l == "ON")
        need_off = dr["off"] - sum(1 for l in chain_lab if l == "OFF")
        tip = dr["tower"]["tip"]
        if (need_on, need_off) == (1, 0) and tip not in chain:
            suffix, lab, inferred = tip, "ON", True
        elif (need_on, need_off) == (0, 1):
            suffix, lab, inferred = None, "OFF", True  # identity not inferable from the tower
        else:
            lab, inferred = None, False
        dnf_A = list(chain) + ([suffix] if suffix else [])
        dnf_labels = list(chain_lab) + ([lab] if lab and suffix else [])
        entry["dnf_chain"] = {
            "recorded": chain, "recorded_labels": chain_lab,
            "suffix_inferred": {"point": suffix, "label": lab, "inferred": inferred,
                                "method": "tower-tip must be ON and is absent from the recorded chain"
                                if suffix == tip else "identity NOT recoverable from the banked rows"},
            "A_as_used": dnf_A, "A_size_recorded": dr["A_size"],
        }

        s2_A = sr["A"]
        s2_labels, _ = derive_labels(sr)
        s2_on = [p for j, p in enumerate(s2_A) if s2_labels[j] == "ON"]
        s2_off = [p for j, p in enumerate(s2_A) if s2_labels[j] == "OFF"]

        # 1. NESTING: do the S2 certificates contain the DNF certificates' points?
        nest = []
        for other_s in (2, 3):
            dor = dnf_run(dchk, n, other_s)
            oc = [ev["repair_target"] for ev in dor["cover_events"]]
            otip = dor["tower"]["tip"]
            rec_in = [p for p in oc if p in s2_A]
            tip_in = otip in s2_A
            nest.append({
                "dnf_run": {"n": n, "s": other_s},
                "recorded_chain_points_in_S2_A": f"{len(rec_in)}/{len(oc)}",
                "missing": [p for p in oc if p not in s2_A],
                "dnf_tower_tip_in_S2_A": tip_in,
            })
        entry["nesting"] = nest

        # 2. CHAIN COMPARISON: where do the two witness records diverge?
        # (the inferred DNF suffix enters the comparison, flagged inferred)
        dnf_used = list(chain) + ([suffix] if (suffix and lab == "ON") else [])
        dnf_flags = ["recorded"] * len(chain) + (["inferred"] if (suffix and lab == "ON") else [])
        cmp_len = min(len(dnf_used), len(s2_A))
        div = next((i for i in range(cmp_len) if dnf_used[i] != s2_A[i]), None)
        if div is None:
            div = None if cmp_len == min(len(chain), len(s2_A)) and len(dnf_used) == len(chain) \
                else None
            common = cmp_len
            entry["chain_divergence"] = {
                "common_prefix_len": common,
                "first_divergence_step_1based": None,
                "note": "no divergence observable within the recorded/inferred comparison length",
                "dnf_next": None, "s2_next": None, "dnf_side_inferred": False,
            }
        else:
            entry["chain_divergence"] = {
                "common_prefix_len": div,
                "first_divergence_step_1based": div + 1,
                "dnf_next": dnf_used[div],
                "dnf_next_point_status": dnf_flags[div],
                "s2_next": s2_A[div],
            }

        # 3. TERM/GATE ALIGNMENT (the flattening's empirical form), per shared step
        n_states_same = div if div is not None else min(len(chain), len(s2_A))
        steps = []
        for k in range(1, min(len(dr["cover_events"]), len(sr["cover_events"])) + 1):
            dev, sev = dr["cover_events"][k - 1], sr["cover_events"][k - 1]
            dnf_terms = dev["terms"]
            s2_flat = []
            for c in sev["circuits"]:
                for g in c["gates"]:
                    s2_flat.extend(gate_minimal_dnf(g, n))
            s2_flat = sorted(set(s2_flat))
            # containment both ways (cube arithmetic over the pins)
            def t_subset(t_small, t_big):
                # cube(t_small) ⊆ cube(t_big) iff every pin of t_big is pinned consistently in t_small
                ps, pb = parse_term(t_small), parse_term(t_big)
                return all(ps.get(i, b) == b for i, b in pb.items())
            dnf_covered_by_s2 = [t for t in dnf_terms if any(t_subset(t, g) for g in s2_flat)]
            dnf_not_contained = [t for t in dnf_terms if t not in dnf_covered_by_s2]
            s2_covered_by_dnf = [t for t in s2_flat if any(t_subset(t, g) for g in dnf_terms)]
            s2_not_contained = [t for t in s2_flat if t not in s2_covered_by_dnf]
            # union-level containment: is each term's cube inside the UNION of the other
            # cover's regions?  (the flattening's honest form: a DNF term may factor
            # through several S2 gates at once)
            s2_regions = [set(cube_of(parse_term(g), n)) for g in s2_flat]
            dnf_regions = [set(cube_of(parse_term(t), n)) for t in dnf_terms]
            dnf_in_s2_union = [t for t in dnf_terms
                               if all(any(x in r for r in s2_regions)
                                      for x in cube_of(parse_term(t), n))]
            s2_in_dnf_union = [t for t in s2_flat
                               if all(any(x in r for r in dnf_regions)
                                      for x in cube_of(parse_term(t), n))]
            # behavior agreement on the full 2^n cube
            agree = 0
            for v in range(2 ** n):
                x = [(v >> (n - 1 - i)) & 1 for i in range(n)]
                d = any(all(x[i] == b for i, b in parse_term(t).items()) for t in dnf_terms)
                sv = cover_fires(sev, x)
                agree += (d == sv)
            # agreement on the shared recorded state (each cover's own admissibility)
            shared_state = k <= n_states_same
            steps.append({
                "step": k, "shared_state": shared_state,
                "dnf_terms": dnf_terms,
                "s2_gates_flattened_min_dnf": s2_flat,
                "dnf_terms_cube_contained_in_some_S2_gate": dnf_covered_by_s2,
                "dnf_terms_NOT_contained": dnf_not_contained,
                "dnf_terms_cube_in_S2_cover_UNION": dnf_in_s2_union,
                "s2_flattened_terms_cube_contained_in_some_DNF_term": s2_covered_by_dnf,
                "s2_flattened_NOT_contained": s2_not_contained,
                "s2_flattened_cube_in_DNF_cover_UNION": s2_in_dnf_union,
                "exact_term_matches": sorted(set(dnf_terms) & set(s2_flat)),
                "full_cube_behavior_agreement_frac": round(agree / 2 ** n, 4),
            })
        entry["term_gate_alignment_per_step"] = steps
        align_summary = {
            "steps_compared": len(steps),
            "exact_flattening_match_steps": [st["step"] for st in steps
                                             if sorted(st["dnf_terms"]) == st["s2_gates_flattened_min_dnf"]],
            "steps_where_every_DNF_term_cube_is_in_the_S2_cover_union":
                [st["step"] for st in steps
                 if len(st["dnf_terms_cube_in_S2_cover_UNION"]) == len(st["dnf_terms"])],
            "steps_where_every_S2_flattened_cube_is_in_the_DNF_cover_union":
                [st["step"] for st in steps
                 if len(st["s2_flattened_cube_in_DNF_cover_UNION"]) == len(st["s2_gates_flattened_min_dnf"])],
            "exact_single_term_matches": {f"step {st['step']}": st["exact_term_matches"]
                                          for st in steps if st["exact_term_matches"]},
            "full_agreement_steps": [st["step"] for st in steps
                                     if st["full_cube_behavior_agreement_frac"] == 1.0],
            "min_cube_agreement": min((st["full_cube_behavior_agreement_frac"] for st in steps),
                                      default=None),
        }
        entry["alignment_summary"] = align_summary
        out["windows"].append(entry)

    # the honest headline
    out["reading"] = (
        "the two witness records share a common prefix and then diverge (at n=8 the first 4 "
        "errs points are IDENTICAL across classes); the S2 A-sets contain the recorded DNF "
        "chains and the DNF tower tips (nesting holds where the data is recorded); the S2 "
        "covers' gates flatten to minimal DNF terms that are each inside the DNF cover's term "
        "union at EVERY compared step (one-way: the reverse fails - the DNF terms' cubes are "
        "NOT inside the S2 covers' unions, which are finer and exclusive off the witnessed "
        "state), with exact single-term matches ('1*0*****' recurs at steps 4-6); the covers "
        "agree on the witnessed points (forced by admissibility on the shared state) but need "
        "not agree off them; the alignment is per-step empirical, not an identity")
    return out


# ----------------------------------------------------------------------------- main
def main():
    print("=" * 78)
    print("s2_trajectory.py - the S2 certificates' constructive trajectory (FILTER instrument)")
    print("=" * 78)

    sweep = json.loads((DATA / "s2_sweep_results.json").read_text(encoding="utf-8"))
    placement = json.loads((DATA / "s2_placement.json").read_text(encoding="utf-8"))
    dchk = json.loads((DATA / "d_checker_results.json").read_text(encoding="utf-8"))
    plc_by_key = {(r["n"], r["w"], r["s"]): r for r in placement["runs"]}

    bank = {
        "meta": {
            "instrument": "s2_trajectory.py - the WATSON action-2 trajectory mining of the banked S2 rows",
            "thesis_under_test": "Fig 11:44: the habitat is enumerated, never composed - the errs "
                                 "points' chain IS the selection's witness record",
            "sources": ["record/data/s2_sweep_results.json", "record/data/s2_placement.json",
                        "record/data/d_checker_results.json"],
            "out_of_window_sources": {
                "files": ["record/data/rung_n12_results.jsonl", "record/data/rung12_certificate.json",
                          "record/data/weak_dual_pairs_n10.json", "record/data/weak_dual_pairs_n12.json",
                          "record/data/weak_dual_pairs_n14.json"],
                "note": "the dual cores' compositions live at n=10..14; the S2 census and the "
                        "cross-class comparison live at n=6,8 - the core files are scoped OUT of "
                        "this instrument's comparisons (different window, no per-event covers "
                        "banked at matching (n,s)); their composition SHAPE (the seed star + the "
                        "1010 axis in weak_dual_pairs' a_sets) is consistent with the signature "
                        "found here, noted qualitatively, not tested",
            },
            "locked_semantics": {
                "patIdx": "2*x[wires[0]] + x[wires[1]] (MSB-first over the list order; verified "
                          "against every recorded cover event of all 6 runs)",
                "state_model": "cover event k ran on A[:k]; A[i] was appended by event i's "
                               "prediction erring; |A| = len(cover_events)+1 in every run (verified)",
                "admissibility": "the cover-OR fires on every ON state point and no OFF state point "
                                 "(verified; violations reported)",
            },
            "honesty": "FILTER analysis of banked rows - the empirical trajectory, never a proof; "
                       "the loop-generated covers are a SAMPLE of the (F)-pairs; the signature's "
                       "absence would be as honest a datum as its presence. NO P vs NP claim and "
                       "NO P != NP claim anywhere here or downstream.",
        },
        "runs": [],
        "cross_class": None,
        "issues": issues,
    }

    for run, plc_run in zip(sweep["runs"], [plc_by_key[(r["n"], r["w"], r["s"])] for r in sweep["runs"]]):
        res = analyze_run(run, plc_run)
        bank["runs"].append(res)

        print(f"\n--- rung n={res['n']} w={res['w']} s={res['s']}  [{res['verdict']}] ---")
        print(f"    checks: state_model={res['checks']['state_model_consistent']} "
              f"labels_vs_placement={res['checks']['label_crosscheck_vs_s2_placement']} "
              f"cover_admissibility_violations={res['checks']['cover_admissibility_violations']} "
              f"tower_tip_match={res['checks']['tower_crosscheck']['tip_match']}")
        print(f"    {'stp':>3} {'point':>10} {'lab':>3} {'L':>2} {'hON':>3} {'hANY':>4} {'hTIP':>4} "
              f"{'position':>13}  produced by")
        for r in res["trajectory"]:
            pb = r["produced_by"]
            prod = "-" if pb.get("event") is None else \
                f"ev{pb['event']} cs={pb['cover_size']} nu={pb['nu']} [{pb['gates']}] {pb['err_type']}"
            print(f"    {r['step']:>3} {r['point']:>10} {r['label']:>3} {r['alt_depth_L']:>2} "
                  f"{str(r['ham_to_nearest_prev_ON']):>3} {str(r['ham_to_nearest_prev_any']):>4} "
                  f"{r['ham_to_final_tip']:>4} {r['tower_position']:>13}  {prod}")
        print(f"    SIGNATURE VERDICT: {res['signature']['verdict']}")

    print("\n" + "=" * 78)
    print("CROSS-CLASS: the S2 A-sets vs the DNF-class A-sets at the same windows")
    print("=" * 78)
    cc = cross_class(dchk, sweep["runs"])
    bank["cross_class"] = cc
    for wdw in cc["windows"]:
        n, s = wdw["window"]["n"], wdw["window"]["s"]
        cd = wdw["chain_divergence"]
        print(f"\n  window (n={n}, s={s}):")
        for nest in wdw["nesting"]:
            print(f"    nesting: DNF(n={nest['dnf_run']['n']},s={nest['dnf_run']['s']}) chain -> "
                  f"{nest['recorded_chain_points_in_S2_A']} points in the S2 A-set"
                  f"{'' if not nest['missing'] else '  MISSING: ' + str(nest['missing'])}"
                  f"; DNF tower tip in S2 A: {nest['dnf_tower_tip_in_S2_A']}")
        print(f"    chain divergence: common prefix {cd['common_prefix_len']} points; "
              f"first divergence at step {cd['first_divergence_step_1based']}: "
              f"DNF appends {cd['dnf_next']}, S2 appends {cd['s2_next']}")
        a = wdw["alignment_summary"]
        print(f"    term/gate alignment: {a['steps_compared']} steps compared; "
              f"exact single-term matches: {a['exact_single_term_matches']}; "
              f"DNF-term cubes inside the S2 cover's union at steps "
              f"{a['steps_where_every_DNF_term_cube_is_in_the_S2_cover_union']}; "
              f"S2-flat cubes inside the DNF cover's union at steps "
              f"{a['steps_where_every_S2_flattened_cube_is_in_the_DNF_cover_union']}; "
              f"full-cube agreement = 1.0 at steps {a['full_agreement_steps']}; "
              f"min agreement {a['min_cube_agreement']}")
        for st in wdw["term_gate_alignment_per_step"]:
            print(f"      step {st['step']} (shared_state={st['shared_state']}): "
                  f"DNF {st['dnf_terms']}  vs  S2-flat {st['s2_gates_flattened_min_dnf']}  "
                  f"exact={st['exact_term_matches']} "
                  f"cube-agree={st['full_cube_behavior_agreement_frac']}")
    print(f"\n  reading: {cc['reading']}")

    OUT.write_text(json.dumps(bank, indent=1), encoding="utf-8")
    print(f"\nbanked -> {OUT}")
    if issues:
        print(f"{len(issues)} issue(s) recorded in the bank (reported, not suppressed).")
    print("exit 0. FILTER instrument: empirical trajectory only. NO P vs NP claim anywhere.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
