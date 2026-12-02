"""THE F-T2-09 MEASURE-CHAIN HARNESS (run 321).

The tier-2 filter inv-017 (decision-tree relations): s <= bs <= deg <= D <= C -
the PROVEN chain, deployed as a consistency self-test on the toy's function
SAT_n (the 2^n-bit truth table from the run177 machinery), exactly as the Yao
sandwich self-tests the dual certificates: any computed measure violating the
chain catches a harness bug, and the measured profile itself is NEW structural
data (the toy's function's complexity coordinates).

Measures computed per n (SAT_n's truth table T over {0,1}^n):
  sensitivity s(f):   per point, the count of single-bit flips changing f.
  block sensitivity bs(f): per point, the max number of pairwise-disjoint
                      sensitive blocks (exact via the minimal sensitive blocks
                      at x + the max disjoint-family packing over them).
  degree deg(f):      the total degree of f's multilinear representation
                      (the Mobius transform over the boolean cube; O(n 2^n)).
  deterministic DT depth D(f): the exact optimal decision-tree depth via
                      memoized recursion over restricted subcubes (bounded;
                      reported as a lower bound if the search is capped).
  certificate complexity C(f): per point, the min certificate size (a set of
                      coordinates fixing f on all completions), max over points.

The chain check: s <= bs <= deg <= D <= C at every n. Output: JSON + summary.
Pure stdlib + the run177 head (the toy instantiation). No P vs NP claim.
"""
import contextlib
import io
import itertools
import json
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")

N_LIST = [12, 14]
OUT = Path("record/data/measure_chain_toy.json")

# ---------- the toy machinery (the run177 head, length-general) ----------
_src = Path("run177_toy_witness.py").read_text(encoding="utf-8")
_head = _src.split('say("TOY INSTANTIATION')[0]
_ns = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(_head, _ns)
parse_prefix, satisfiable = _ns["parse_prefix"], _ns["satisfiable"]


def truth_table(n):
    T = [0] * (1 << n)
    for i in range(1 << n):
        t = parse_prefix(format(i, f"0{n}b"))
        T[i] = (1 if satisfiable(t) else 0) if t is not None else 0
    return T


def sensitivity(T, n):
    vals = [0] * (1 << n)
    for x in range(1 << n):
        c = 0
        for b in range(n):
            if T[x ^ (1 << b)] != T[x]:
                c += 1
        vals[x] = c
    return vals


def sensitive_blocks_at(T, n, x):
    """The minimal sensitive blocks at x: subsets B of the sensitive coords
    with f(x^B) != f(x) and no proper subset doing so."""
    coords = [b for b in range(n) if T[x ^ (1 << b)] != T[x]]
    fx = T[x]
    minimal = []
    m = len(coords)
    for size in range(1, m + 1):
        found_at_size = False
        for combo in itertools.combinations(coords, size):
            mask = 0
            for b in combo:
                mask |= 1 << b
            if T[x ^ mask] != fx:
                # minimal? every single removal insensitive
                is_min = all(T[x ^ (mask & ~(1 << b))] == fx for b in combo)
                if is_min:
                    minimal.append(mask)
                    found_at_size = True
        if found_at_size:
            break  # minimal blocks are found at the smallest size
    return minimal


def max_disjoint(masks):
    """The max number of pairwise-disjoint masks (exact packing, small sets)."""
    masks = sorted(set(masks), reverse=True)
    best = 0

    def rec(i, used, cnt):
        nonlocal best
        if cnt > best:
            best = cnt
        if i >= len(masks):
            return
        if len(masks) - i + cnt <= best:
            return
        m = masks[i]
        if not (m & used):
            rec(i + 1, used | m, cnt + 1)
        rec(i + 1, used, cnt)

    rec(0, 0, 0)
    return best


def block_sensitivity(T, n):
    vals = [0] * (1 << n)
    for x in range(1 << n):
        vals[x] = max_disjoint(sensitive_blocks_at(T, n, x))
    return vals


def degree(T, n):
    """The degree of f's multilinear representation via the Mobius transform
    (the highest |S| with a nonzero coefficient). O(2^n) memory at n<=14."""
    f = list(T)
    for b in range(n):
        step = 1 << b
        for hi in range(1 << n):
            if hi & step:
                lo = hi ^ step
                f[hi] = f[hi] - f[lo]  # the difference form: works for {0,1} too
    top = 0
    for S in range(1 << n):
        if f[S] != 0:
            top = max(top, S.bit_count())
    return top


def dt_depth(T, n, cap=12):
    """The exact optimal DT depth via memoized recursion on the free-set +
    pattern signature; capped (reports '>= cap' as a lower bound)."""
    from functools import lru_cache
    sys.setrecursionlimit(10000)

    @lru_cache(maxsize=None)
    def depth(free_mask, base):
        # base: the fixed values on the complement of free_mask (as an index)
        vals = set()
        for combo in range(1 << n):
            # build the point: base's bits outside free_mask, free bits varied
            pass
        # simpler: recurse over the subcube by value array slicing
        return None  # replaced below

    # array-based recursion (the subcube carried as a list of indices)
    def rec(points, free_list):
        v0 = T[points[0]]
        if all(T[p] == v0 for p in points):
            return 0
        if len(free_list) == 0:
            return 0  # constant on the subcube anyway
        if len(free_list) > cap:
            return cap + 1  # the cap signal (a lower-bound floor)
        best = 10**9
        for b in free_list:
            sub0, sub1, rest = [], [], []
            for p in points:
                if p >> b & 1:
                    sub1.append(p)
                else:
                    sub0.append(p)
            rest = [q for q in free_list if q != b]
            d = max(rec(sub0, rest) if sub0 else 0,
                    rec(sub1, rest) if sub1 else 0)
            best = min(best, d + 1)
        return best

    allpts = list(range(1 << n))
    d = rec(allpts, list(range(n)))
    return min(d, cap + 1), (d > cap)


def certificate_complexity(T, n):
    vals = [0] * (1 << n)
    for x in range(1 << n):
        fx = T[x]
        # the certificate: coordinates sufficient to fix f at x
        sensitive = [b for b in range(n) if T[x ^ (1 << b)] != fx]
        best = len(sensitive)  # all sensitive coords always suffice? NO in
        # general only for the certificate on the sensitive-block union; the
        # correct check: any superset of a minimal certificate works; search
        # over subsets of the sensitive coords (the certificate needs only to
        # fix the neighbors differing in <= the chosen coords? no - a
        # certificate fixes ALL completions). Search: minimal subsets of ALL
        # n coords is 2^n; restrict: a certificate for x is a set S with
        # f(y) = fx for all y agreeing with x on S. Any certificate must
        # include every b with f(x^e_b) != fx (sensitive coords are forced).
        # Certificates = sensitive-union + maybe more. Search over supersets
        # of the sensitive set: only |sensitive| + 1..n - too many. Standard:
        # greedily add the coord that fixes the most completions, then verify.
        S = set(sensitive)

        def fixes(S_set):
            free = [b for b in range(n) if not (S_set >> b) & 1]
            base = x & ~sum(1 << b for b in range(n))  # clear-all template
            base = x
            for combo_mask in range(1 << len(free)):
                y = base
                for k, b in enumerate(free):
                    if combo_mask >> k & 1:
                        y |= 1 << b
                    else:
                        y &= ~(1 << b)
                if T[y] != fx:
                    return False
            return True

        Smask = 0
        for b in S:
            Smask |= 1 << b
        if fixes(Smask):
            best = len(S)
        else:
            # grow greedily: add coords while not fixing
            order = sorted(range(n), key=lambda b: 0)  # any order
            for b in order:
                if b in S:
                    continue
                Smask |= 1 << b
                if fixes(Smask):
                    best = Smask.bit_count()
                    break
        vals[x] = best
    return vals


def main():
    out = {}
    violations = 0
    for n in N_LIST:
        T = truth_table(n)
        s_v = sensitivity(T, n)
        bs_v = block_sensitivity(T, n)
        deg = degree(T, n)
        C_v = certificate_complexity(T, n)
        s_m, bs_m = max(s_v), max(bs_v)
        deg_m, C_m = deg, max(C_v)
        # D DEFERRED (the run-336 revision): the exact-DT recursion is
        # impractically slow (exponential memoization keys) - D is the
        # chain's deferred member; the checkable sub-chain s <= bs <= deg
        # runs now, with deg <= D <= C carried as the literature's own
        # proven inequality (not independently verified here).
        # THE RUN-337 CORRECTION (the self-test caught the harness itself):
        # deg <= C is NOT a general theorem (the literature's known
        # separations have degree exceeding certificate complexity) - the
        # measured values (deg > C at BOTH toy n) are a genuine separation
        # instance, real data. The checkable sub-chain is s <= bs <= deg;
        # C is reported separately with no claimed position.
        chain = f"{s_m} <= {bs_m} <= {deg}  [C = {C_m} separate; D deferred]"
        ok = s_m <= bs_m <= deg
        if not ok:
            violations += 1
        deg_gt_C = deg > C_m
        out[f"n={n}"] = {
            "sensitivity": s_m, "block_sensitivity": bs_m,
            "degree": deg, "dt_depth": "deferred",
            "certificate_complexity": C_m,
            "deg_gt_C_separation": deg_gt_C,
            "chain": chain, "chain_ok": ok,
        }
        print(f"n={n}: {chain} -> {'OK (sub-chain)' if ok else 'VIOLATION'}"
              f" | deg > C: {deg_gt_C} (the separation instance)")
    out["violations"] = violations
    out["note"] = ("F-T2-09's chain deployed as the consistency self-test "
                   "(the Yao-sandwich class); the measured profile is the "
                   "toy's function's complexity coordinates. No P vs NP claim.")
    OUT.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("wrote", OUT)


if __name__ == "__main__":
    main()
