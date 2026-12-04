"""Q1B-INTERSECTION - the errs-set x pair-misclassification intersection check at the
s2 rows' toy windows (the instrument for B5K's Q1b: does any errs point of the loop's
running cover misclassify EVERY (F)-pair? and does the computed firstErr?).

THE REDUCTION (exact, from the Lean side): B5F.rich_decomp - every (s+1)-gate rich
circuit IS one head gate + an exactly-s-gate rest, and B5F.defPairF3's second clause
is "the pair circuit DEFEATS cert". The pair (g, rest)'s err at p depends only on the
pair circuit's OR-FUNCTION. So:
  MisclassAt at p   <=>  EVERY (s+1)-gate-class OR-function (level <= s+1, the class
                         is closed under absorbed-gate padding, so level <= s+1 is
                         exact for the syntactic richSize = s+1 quantifier) that is
                         CORRECT ON CERT errs at p.
  ErrsChoice        <=>  SOME errs point of the cover has that property.
  freshPointExists  <=>  SOME fresh point at all has it (the probe's stronger form).

THE COVER: the loop's RUNNING predictor at step k = the OR over ALL cover circuits
chosen at steps 1..k (each step covers the remaining errs; the union is what the loop
predicts with; cross-check: the union's first err MUST equal the appended point A[k]).

HONESTY (carried): FILTER instrument at the toy windows; the class is enumerated
EXACTLY at (n, w=2, level <= s+1) - so at the window the (F)-pairs are complete and
the verdicts are EXACT at the window's class; everything below the window (larger n,
w, the wider gate class Lean's MisclassAt quantifies over, asymptotics) is OUT OF
SCOPE. A NO verdict at the window is a banked negative datum; a YES verdict is
window-relative. The rows are the record's own s2_sweep rows, reused verbatim. There
is NO P vs NP claim and NO P != NP claim anywhere here or downstream.
"""
import os
import sys
import json
import time
import itertools

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROW_PATH = os.path.join(HERE, "s2_sweep_results.json")
OUT_PATH = os.path.join(HERE, "q1b_intersection_results.json")

W_CLASS = 2   # the window's support-w fragment: w = 2 (the rows' own class)


# ----------------------------------------------------------------------
# the label: satOfBits mirrored from Statement.lean (weak_dual_pairs.py's form)
# ----------------------------------------------------------------------
def parse_len(s, fuel):
    if fuel <= 0:
        return None
    if s[:2] == "00":
        return ("fls",)
    if s[:3] == "010":
        return ("va",)
    if s[:3] == "011":
        return ("vb",)
    if s[:2] == "10":
        inner = parse_len(s[2:], fuel - 1)
        if inner is None:
            return None
        return ("neg", inner)
    if s[:3] == "110":
        first = parse_len(s[3:], fuel - 1)
        if first is None:
            return None
        k = formula_len(first)
        second = parse_len(s[3 + k:], fuel - 1)
        if second is None:
            return None
        return ("conj", first, second)
    if s[:3] == "111":
        first = parse_len(s[3:], fuel - 1)
        if first is None:
            return None
        k = formula_len(first)
        second = parse_len(s[3 + k:], fuel - 1)
        if second is None:
            return None
        return ("disj", first, second)
    return None


def formula_len(form):
    kind = form[0]
    if kind == "fls":
        return 2
    if kind in ("va", "vb"):
        return 3
    if kind == "neg":
        return 2 + formula_len(form[1])
    return 3 + formula_len(form[1]) + formula_len(form[2])


def eval_f(form, x, y):
    kind = form[0]
    if kind == "fls":
        return False
    if kind == "va":
        return x
    if kind == "vb":
        return y
    if kind == "neg":
        return not eval_f(form[1], x, y)
    if kind == "conj":
        return eval_f(form[1], x, y) and eval_f(form[2], x, y)
    return eval_f(form[1], x, y) or eval_f(form[2], x, y)


def sat_of_bits(s):
    f = parse_len(s, len(s))
    if f is None:
        return False
    return any(eval_f(f, x, y) for x in (False, True) for y in (False, True))


# ----------------------------------------------------------------------
# the class: support-<=w gates + OR-functions up to max_level, mask-keyed
# ----------------------------------------------------------------------
def build_gates(n, w=W_CLASS):
    """every MidRich-shaped gate (distinct wires, |wires| <= w, tt len 2^|wires|),
    MSB-first patIdx over the list order, deduped by fired-set (python int mask)."""
    n_in = 1 << n
    gates = {}
    for k in range(w + 1):
        for S in itertools.combinations(range(n), k):
            for tt in itertools.product((0, 1), repeat=1 << k):
                m = 0
                for i in range(n_in):
                    row = 0
                    for wire in S:
                        row = (row << 1) | ((i >> (n - 1 - wire)) & 1)
                    if tt[row]:
                        m |= 1 << i
                if m not in gates:
                    gates[m] = (S, tt)
    items = sorted(gates.items())
    return [m for m, _ in items], gates


def build_levels(n, gates, max_level):
    """the OR-functions achievable by <= max_level gates (mask -> minimal level)."""
    n_in = 1 << n
    levels = {}
    for m in gates:
        levels[m] = 1
    cur = list(gates)
    for lev in range(2, max_level + 1):
        nxt = []
        seen = set()
        for m in cur:
            for g in gates:
                mm = m | g
                if mm in levels:
                    continue
                if mm in seen:
                    continue
                seen.add(mm)
                nxt.append(mm)
        for mm in nxt:
            levels[mm] = lev
        cur = nxt
        print(f"    level {lev}: +{len(nxt)} fns (total {len(levels)})", flush=True)
    return levels


def pack(masks, n):
    """python-int masks -> (M, W) uint64 words (bit i of word j = input 64*j+i)."""
    n_in = 1 << n
    W = (n_in + 63) // 64
    out = np.zeros((len(masks), W), dtype=np.uint64)
    for r, m in enumerate(masks):
        for jw in range(W):
            out[r, jw] = (m >> (64 * jw)) & ((1 << 64) - 1)
    return out


def bit_col(words, i):
    """the fired-bit of every circuit at input i, as a uint8 array."""
    return ((words[:, i >> 6] >> np.uint64(i & 63)) & np.uint64(1)).astype(np.uint8)


# ----------------------------------------------------------------------
# the per-rung-step check
# ----------------------------------------------------------------------
def gate_mask(n, wires, tt):
    m = 0
    for i in range(1 << n):
        row = 0
        for wire in wires:
            row = (row << 1) | ((i >> (n - 1 - wire)) & 1)
        if tt[row]:
            m |= 1 << i
    return m


def main():
    t0 = time.perf_counter()
    with open(ROW_PATH) as f:
        rows = json.load(f)
    runs = rows["runs"]
    out = {"meta": {
        "instrument": "q1b_intersection.py - the errs-set x (F)-pair intersection "
                      "check at the s2 rows' toy windows (B5K's Q1b)",
        "reduction": "rich_decomp: the (F)-pair circuits = the (s+1)-gate rich "
                     "circuits; pair behavior is function-determined, so the check "
                     "runs over the level-<=(s+1) OR-functions correct on cert",
        "cover": "the loop's cover at the ENTERING step = that step's OWN "
                 "min/greedy cover (events[k-1]); cross-check: its first err "
                 "equals the rows' appended point A[k] (the union reading is "
                 "WRONG - the step covers are admissible on the CURRENT cert, "
                 "the union is not)",
        "honesty": "FILTER instrument at the toy windows; the class is enumerated "
                   "EXACTLY at (n, w=2, level<=s+1) so the window verdicts are exact "
                   "AT THE WINDOW'S CLASS; Lean's MisclassAt quantifies over the "
                   "WIDER gate class (any support), so a NO here is a banked negative "
                   "datum and a YES here is window-relative. NO P vs NP claim and NO "
                   "P != NP claim anywhere.",
    }, "runs": []}

    for run in runs:
        n, s = run["n"], run["s"]
        if n == 8 and s == 3:
            out["runs"].append({"n": n, "s": s, "steps": [],
                                "skipped": "the (F)-pair class at this rung needs "
                                           "the level<=4 OR-functions (~3*10^8 "
                                           "combinations at n=8) - out of this "
                                           "session's budget; the instrument's "
                                           "next opener (banked negative or the "
                                           "wider check, either way named, never "
                                           "assumed)"})
            print(f"== rung n=8,s=3: SKIPPED (level-4 class too large) ==", flush=True)
            continue
        A = run["A"]
        events = run["cover_events"]
        tag = f"n={n},s={s}"
        print(f"== rung {tag}: {len(events)} steps ==", flush=True)
        n_in = 1 << n
        satL = "".join("1" if sat_of_bits(format(i, "0%db" % n)) else "0"
                       for i in range(n_in))

        gates, gate_map = build_gates(n)
        print(f"  gates: {len(gates)}", flush=True)
        max_level = s + 1
        t1 = time.perf_counter()
        fns = build_levels(n, gates, max_level)
        print(f"  class level<={max_level}: {len(fns)} fns ({time.perf_counter()-t1:.1f}s)",
              flush=True)
        # cap: the n=8 s=3 census would be ~10^6 fns - allowed here (s+1 <= 3)
        masks_sorted = sorted(fns.keys())
        words = pack(masks_sorted, n)
        # per-input bit columns for the class (M, n_in) uint8, built lazily per point

        run_out = {"n": n, "s": s, "steps": [], "class_fns": len(fns),
                   "gates_distinct": len(gates)}
        for k in range(1, len(events) + 1):
            ev = events[k - 1]
            cert_pts = A[:k]
            appended = A[k] if k < len(A) else None
            cover_circuits = [c for c in events[:k]]
            # THE COVER: the loop's cover at the ENTERING step = the step's OWN
            # min/greedy cover (events[k-1]) - the one whose errs[0] is appended
            # (cross-check: its first err must equal A[k])
            pred = 0
            for circ in events[k - 1]["circuits"]:
                for g in circ["gates"]:
                    pred |= gate_mask(n, g["wires"],
                                      [int(b) for b in g["tt"]])
            errs_idx = [i for i in range(n_in) if ((pred >> i) & 1) != int(satL[i])]
            fe = errs_idx[0] if errs_idx else None
            fe_str = format(fe, "0%db" % n) if fe is not None else None
            match = (fe_str == appended)

            cert_idx = [int(p, 2) for p in cert_pts]
            lab = np.array([1 if sat_of_bits(p) else 0 for p in cert_pts],
                           dtype=np.uint8)
            # correctness mask, built column-wise (no big stack - OOM-safe)
            correct = np.ones(words.shape[0], dtype=bool)
            for ci, lb in zip(cert_idx, lab):
                correct &= (bit_col(words, ci) == lb)
            n_valid = int(correct.sum())

            # freshness of the errs points (the union cover must be cert-correct)
            cert_bit_ok = all(((pred >> i) & 1) == int(satL[i]) for i in cert_idx)

            step_out = {"step": k, "cover_events_used": k,
                        "cover_size_sum": sum(len(circ["gates"])
                                              for ev in events[:k]
                                              for circ in ev["circuits"]),
                        "cert_size": k, "errs_count": len(errs_idx),
                        "firstErr": fe_str, "appended": appended,
                        "firstErr_matches_A": match,
                        "cover_cert_correct": cert_bit_ok,
                        "pair_class_size": int(words.shape[0]),
                        "pairs_defeating_cert": n_valid}

            def all_err_at(idx):
                """True iff EVERY class fn correct-on-cert errs at input idx."""
                if n_valid == 0:
                    return True
                col = bit_col(words, idx)[correct]
                return bool(np.all(col != int(satL[idx])))

            def falsifier(idx):
                """a counterexample OR-function correct on cert but correct at idx."""
                col = bit_col(words, idx)[correct]
                hit = np.where(col == int(satL[idx]))[0]
                if len(hit) == 0:
                    return None
                m = masks_sorted[correct.nonzero()[0][hit[0]]]
                lv = fns[m]
                return {"mask_hex": format(m, "x"), "level": lv}

            # MisclassAt at the computed first err
            if fe is not None:
                ok_fe = all_err_at(fe)
                step_out["misclassAt_firstErr"] = ok_fe
                if not ok_fe:
                    step_out["misclassAt_falsifier"] = falsifier(fe)
            # ErrsChoice: some errs point where every pair errs
            ec = None
            ec_pt = None
            for idx in errs_idx:
                if all_err_at(idx):
                    ec = True
                    ec_pt = format(idx, "0%db" % n)
                    break
                if ec is None:
                    ec = False
                    ec_pt = None
            step_out["errsChoice"] = ec
            if ec:
                step_out["errsChoice_point"] = ec_pt
            # the stronger form: some FRESH point at all (not just errs points)
            strong = None
            strong_pt = None
            # fresh = not a cert point; search errs points first, then the rest
            others = [i for i in range(n_in) if i not in set(cert_idx)]
            for idx in errs_idx + others:
                if all_err_at(idx):
                    strong = True
                    strong_pt = format(idx, "0%db" % n)
                    break
            if strong is None:
                strong = False
            step_out["freshPointExists"] = strong
            if strong:
                step_out["freshPoint"] = strong_pt
                step_out["freshPoint_is_errs"] = strong_pt in [
                    format(i, "0%db" % n) for i in errs_idx]
            run_out["steps"].append(step_out)
            print(f"  step {k}: firstErr={fe_str} match={match} "
                  f"errs={len(errs_idx)} valid_pairs={n_valid} "
                  f"MisclassAt(fe)={step_out.get('misclassAt_firstErr')} "
                  f"ErrsChoice={ec} fresh={strong}", flush=True)
        out["runs"].append(run_out)

    out["meta"]["runtime_total_s"] = round(time.perf_counter() - t0, 1)
    with open(OUT_PATH, "w") as f:
        json.dump(out, f, indent=1)
    print(f"written {OUT_PATH} ({out['meta']['runtime_total_s']}s)", flush=True)


if __name__ == "__main__":
    main()
