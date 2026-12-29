r"""Exact finite ground test for the Lambda-bond (coset-pairing counting bond).

Room 48 (records-only; no Lean edits).  All arithmetic is exact integer/bitmask
arithmetic over the full Boolean cube; no sampling approximation is used in the
exhaustive ranges.  Output: newmath_48_ground_results.json.

Objects tested:
  f : {0,1}^n -> {0,1}  (truth table as a 2^n-bit integer, bit x = f(x))
  V = F_2^n; a coset q = a + H (H a linear subspace, dim d, |q| = 2^d)
  Leaf certificates (each = one SAT decision on a derived poly-size circuit):
    Z : a_q = 0                        -> weight 0
    F : a_q = 2^d                      -> weight 2^d
    H : exists h in H\{0} with f(x^h) = 1-f(x) for all x in q
        (pi_h(x) = x^h is a fixed-point-free involution on q)
                                       -> weight 2^(d-1)
    A : d = 0 (singleton)              -> weight f(x)
  Lambda-tree T: binary coset-refinement tree (root V), leaves labeled Z/F/H/A.
  Identity (T1): #f = W(C,T) = sum of leaf weights, exactly.
  Price: act(T) = #leaves (SAT decisions); desc(T) = bits to specify the
         splitting functionals and leaf labels; res(T) = #A leaves.
  Lambda*(f) = min over Lambda-trees of act(T)  (exact DP over cosets).

Uniform (truth-table-blind) U-bond: one fixed subspace H for the whole cube,
  price_U(H, f) = #cosets(H) + (#inputs in unresolved cosets of f).
"""

import json
import random
import time
from collections import Counter

OUT = "scripts/newmath_48_ground_results.json"


def xor_mask(mask, h):
    """Translate a point-bitmask (bit x) by h: bit x set iff old bit (x^h) set."""
    out = 0
    m = mask
    while m:
        low = m & -m
        x = low.bit_length() - 1
        out |= 1 << (x ^ h)
        m ^= low
    return out


def make_shifter(n):
    """Byte-table bit permutation: shift(mask, h) = xor_mask(mask, h), O(2^n/8)."""
    N = 1 << n
    nbytes = (N + 7) // 8
    tables = []
    for h in range(N):
        tabs = []
        for b in range(nbytes):
            tab = [0] * 256
            for v in range(256):
                out = 0
                for i in range(8):
                    if v & (1 << i):
                        x = 8 * b + i
                        if x < N:
                            out |= 1 << (x ^ h)
                tab[v] = out
            tabs.append(tab)
        tables.append(tabs)

    def shift(mask, h):
        out = 0
        for b, tab in enumerate(tables[h]):
            out ^= tab[(mask >> (8 * b)) & 255]
        return out
    return shift


def all_subspaces(n):
    """All linear subspaces of F_2^n, as sorted lists of their elements."""
    N = 1 << n
    cur = {frozenset([0])}
    for v in range(1, N):
        nxt = set(cur)
        for H in cur:
            newH = set(H)
            for h in H:
                newH.add(h ^ v)
            nxt.add(frozenset(newH))
        cur = nxt
    return [sorted(H) for H in sorted(cur, key=lambda s: (len(s), sorted(s)))]


def build_cosets(n, shift):
    """All cosets over all subspaces, with their HALF directions and splits."""
    N = 1 << n
    subspaces = all_subspaces(n)
    cosets = []
    by_mask = {}
    for H in subspaces:
        d = len(H).bit_length() - 1
        Hmask = 0
        for h in H:
            Hmask |= 1 << h
        covered = 0
        for r in range(N):
            if covered & (1 << r):
                continue
            qmask = shift(Hmask, r)
            covered |= qmask
            by_mask[qmask] = len(cosets)
            cosets.append({
                "mask": qmask, "dim": d, "size": 1 << d, "H": H,
                "half_h": [h for h in H if h],
                "splits": [],
            })
    # splits by nonzero linear functional nonconstant on H (only 2^d - 1
    # distinct hyperplane splits; generate from the dual basis of H)
    for c, obj in enumerate(cosets):
        qmask = obj["mask"]
        H = obj["H"]
        d = obj["dim"]
        seen = set()
        # build a dual basis w_0..w_{d-1} with <w_i, h_j> = delta_ij
        basis = []
        span = {0}
        for h in H:
            if h not in span:
                basis.append(h)
                span = {s ^ h for s in span} | span
        assert len(basis) == d
        dual = []
        for j in range(d):
            w = 1 << n  # sentinel, search over V
            for cand in range(1, N):
                if all(((cand & basis[k]).bit_count() % 2) == (1 if k == j else 0)
                       for k in range(d)):
                    w = cand
                    break
            assert w < (1 << n)
            dual.append(w)
        for comb in range(1, 1 << d):
            w = 0
            for j in range(d):
                if comb & (1 << j):
                    w ^= dual[j]
            q0 = 0
            m = qmask
            while m:
                low = m & -m
                x = low.bit_length() - 1
                if (w & x).bit_count() % 2 == 0:
                    q0 |= low
                m ^= low
            q1 = qmask ^ q0
            obj["splits"].append((by_mask[q0], by_mask[q1]))
    order = sorted(range(len(cosets)), key=lambda i: (cosets[i]["dim"], cosets[i]["mask"]))
    rank = {old: new for new, old in enumerate(order)}
    for obj in cosets:
        obj["splits"] = [(rank[a], rank[b]) for a, b in obj["splits"]]
    return [cosets[i] for i in order], subspaces


def lambda_star(f, cosets, shift):
    """Exact minimum leaf count Lambda*(f), plus one optimal tree's leaf labels."""
    INF = 10 ** 9
    cost = [INF] * len(cosets)
    label = [None] * len(cosets)
    for i, obj in enumerate(cosets):
        qmask = obj["mask"]
        fq = f & qmask
        a = fq.bit_count()
        size = obj["size"]
        d = obj["dim"]
        best = INF
        lab = None
        if a == 0:
            best, lab = 1, "Z"
        elif a == size:
            best, lab = 1, "F"
        elif d == 0:
            best, lab = 1, "A"
        else:
            for h in obj["half_h"]:
                # pi_h(x) = x^h pairs q into size/2 pairs; anti-invariance means
                # exactly one accepting point per pair (no orientation assumption).
                if a * 2 == size and (fq & shift(fq, h)) == 0:
                    best, lab = 1, "H"
                    break
        if best == INF:
            for c0, c1 in obj["splits"]:
                s = cost[c0] + cost[c1]
                if s < best:
                    best, lab = s, "S"
        cost[i] = best
        label[i] = lab
    return cost[-1], cost, label


def tree_weight(f, cosets, cost, label, shift, i=None, trace=None):
    """Recompute the exact count from the chosen Lambda-tree (T1 identity test)."""
    if i is None:
        i = len(cosets) - 1   # the full space V is the unique dim-n coset
    obj = cosets[i]
    qmask = obj["mask"]
    fq = f & qmask
    a = fq.bit_count()
    lab = label[i]
    if lab == "S":
        for c0, c1 in obj["splits"]:
            if cost[c0] + cost[c1] == cost[i]:
                return tree_weight(f, cosets, cost, label, shift, c0, trace) + \
                       tree_weight(f, cosets, cost, label, shift, c1, trace)
        raise AssertionError("no optimal split found")
    if trace is not None:
        trace.append((lab, obj["dim"], a))
    if lab == "Z":
        assert a == 0
        return 0
    if lab == "F":
        assert a == obj["size"]
        return obj["size"]
    if lab == "H":
        assert a * 2 == obj["size"]
        assert any((fq & shift(fq, h)) == 0 for h in obj["half_h"])
        return obj["size"] // 2
    if lab == "A":
        assert obj["dim"] == 0
        return a
    raise AssertionError("unknown label")


def uniform_U_price(n, f, subspaces, shift):
    """Exact minimum U-bond price over all fixed subspaces H (no refinement)."""
    N = 1 << n
    best = None
    best_d = None
    for H in subspaces:
        d = len(H).bit_length() - 1
        Hmask = 0
        for h in H:
            Hmask |= 1 << h
        covered = 0
        residual_inputs = 0
        for r in range(N):
            if covered & (1 << r):
                continue
            qmask = shift(Hmask, r)
            covered |= qmask
            fq = f & qmask
            a = fq.bit_count()
            size = 1 << d
            if a == 0 or a == size:
                continue
            if d > 0 and a * 2 == size and \
                    any((fq & shift(fq, h)) == 0 for h in H if h):
                continue
            residual_inputs += size
        price = (N >> d) + residual_inputs
        if best is None or price < best:
            best, best_d = price, d
    return best, best_d


def main():
    t0 = time.time()
    res = {"n_exhaustive": {}, "n_families": {}, "uniform_U": {}, "tradeoff": {}}
    rng = random.Random(48)

    for n in (2, 3, 4):
        ts = time.time()
        shift = make_shifter(n)
        cosets, subspaces = build_cosets(n, shift)
        N = 1 << n
        Nfun = 1 << N
        dist = Counter()
        failures = 0
        examples_max = []
        cur_max = 0
        for f in range(Nfun):
            lam, cost, label = lambda_star(f, cosets, shift)
            w = tree_weight(f, cosets, cost, label, shift)
            if w != f.bit_count():
                failures += 1
            dist[lam] += 1
            if lam > cur_max:
                cur_max = lam
                examples_max = []
            if lam == cur_max and len(examples_max) < 6:
                examples_max.append({"tt_hex": format(f, "0%dX" % (N // 4)),
                                     "count": f.bit_count(), "lambda": lam})
        maxlam = max(dist)
        def mask_of(pred):
            m = 0
            for x in range(N):
                if pred(x):
                    m |= 1 << x
            return m
        fams = {
            "AND": mask_of(lambda x: x == N - 1),
            "OR": mask_of(lambda x: x != 0),
            "PARITY": mask_of(lambda x: x.bit_count() % 2 == 1),
            "MAJORITY": mask_of(lambda x: x.bit_count() * 2 > n),
            "NEEDLE_0": mask_of(lambda x: x == 0),
            "ZERO": mask_of(lambda x: False),
            "ONE": mask_of(lambda x: True),
        }
        family = {}
        for name, f in fams.items():
            lam, cost, label = lambda_star(f, cosets, shift)
            w = tree_weight(f, cosets, cost, label, shift)
            u, ud = uniform_U_price(n, f, subspaces, shift)
            tr = []
            assert tree_weight(f, cosets, cost, label, shift, trace=tr) == f.bit_count()
            family[name] = {"count": f.bit_count(), "lambda_star": lam,
                            "identity_ok": w == f.bit_count(),
                            "U_price": u, "U_opt_dim": ud,
                            "optimal_leaf_labels": [(t[0], t[1], t[2]) for t in tr]}
        res["n_exhaustive"][str(n)] = {
            "num_functions": Nfun,
            "num_cosets": len(cosets),
            "identity_failures": failures,
            "lambda_star_distribution": {str(k): v for k, v in sorted(dist.items())},
            "min_lambda": min(dist), "max_lambda": maxlam,
            "num_at_max": dist[maxlam],
            "examples_at_max": examples_max,
            "named_families": family,
        }
        print("n=%d functions=%d cosets=%d identity_failures=%d min=%d max=%d at_max=%d secs=%.1f"
              % (n, Nfun, len(cosets), failures, min(dist), maxlam, dist[maxlam],
                 time.time() - ts), flush=True)

    for n in (5, 6):
        ts = time.time()
        shift = make_shifter(n)
        cosets, subspaces = build_cosets(n, shift)
        N = 1 << n
        def mask_of(pred):
            m = 0
            for x in range(N):
                if pred(x):
                    m |= 1 << x
            return m
        fams = {
            "AND": mask_of(lambda x: x == N - 1),
            "OR": mask_of(lambda x: x != 0),
            "PARITY": mask_of(lambda x: x.bit_count() % 2 == 1),
            "MAJORITY": mask_of(lambda x: x.bit_count() * 2 > n),
            "NEEDLE_0": mask_of(lambda x: x == 0),
            "ZERO": mask_of(lambda x: False),
            "ONE": mask_of(lambda x: True),
        }
        out = {"num_cosets": len(cosets), "families": {}, "random_sample": {}}
        for name, f in fams.items():
            lam, cost, label = lambda_star(f, cosets, shift)
            w = tree_weight(f, cosets, cost, label, shift)
            u, ud = uniform_U_price(n, f, subspaces, shift)
            out["families"][name] = {"count": f.bit_count(), "lambda_star": lam,
                                     "identity_ok": w == f.bit_count(),
                                     "U_price": u, "U_opt_dim": ud}
        out["linear_bound_witness"] = None   # first exact f with Lambda*(f) > n
        for r in (16, 64, 256, 1024):
            lams = []
            ident_fail = 0
            for _ in range(r):
                f = rng.getrandbits(N)
                lam, cost, label = lambda_star(f, cosets, shift)
                if tree_weight(f, cosets, cost, label, shift) != f.bit_count():
                    ident_fail += 1
                lams.append(lam)
                if lam > n and out["linear_bound_witness"] is None:
                    trace = []
                    w = tree_weight(f, cosets, cost, label, shift, trace=trace)
                    assert w == f.bit_count()
                    out["linear_bound_witness"] = {
                        "tt_hex": format(f, "0%dX" % (N // 4)),
                        "count": f.bit_count(), "lambda_star": lam,
                        "identity_ok": True,
                        "optimal_leaf_labels": [(t[0], t[1], t[2]) for t in trace],
                    }
            out["random_sample"][str(r)] = {
                "min": min(lams), "max": max(lams),
                "mean": sum(lams) / r,
                "num_above_n": sum(1 for x in lams if x > n),
                "identity_failures": ident_fail,
            }
        res["n_families"][str(n)] = out
        print("n=%d families+random done; num_cosets=%d secs=%.1f"
              % (n, len(cosets), time.time() - ts), flush=True)

    # Uniform U-bond exact tradeoff for the needle:
    # for any subspace H of dim d, #cosets * residual_inputs = 2^n exactly.
    for n in range(2, 11):
        N = 1 << n
        amgm = (1 << (n // 2)) + (1 << (n - n // 2))
        entry = {"am_gm_bound": amgm}
        if n <= 6:
            needle = 1 << (N - 1)
            shift = make_shifter(n)
            subspaces = all_subspaces(n)
            prices = []
            products = set()
            for H in subspaces:
                d = len(H).bit_length() - 1
                Hmask = sum(1 << h for h in H)
                covered = 0
                residual = 0
                for r in range(N):
                    if covered & (1 << r):
                        continue
                    qmask = shift(Hmask, r)
                    covered |= qmask
                    if (needle & qmask) == 0 or (needle & qmask) == qmask:
                        continue
                    if d > 1:   # needle a_q = 1; HALF needs a_q = 2^(d-1)
                        residual += (1 << d)
                    elif d == 1:
                        continue  # a_q = 1 = 2^0 -> HALF resolves the pair
                price = (N >> d) + residual
                prices.append(price)
                if d >= 2:
                    products.add((N >> d) * residual)
            entry.update({
                "mode": "exhaustive_over_all_subspaces",
                "num_subspaces": len(subspaces),
                "min_price": min(prices),
                "achieves_am_gm": min(prices) == amgm,
                "products_for_dim_ge_2": sorted(products),
                "product_equals_2_pow_n": products == {N},
            })
        else:
            # Verified analytically at n<=6: for the needle, every subspace of
            # dimension d has residual 0 if d=1 else 2^d (d>=2), so min over
            # subspaces equals min over d of 2^(n-d) + 2^d.
            prices = [(N >> d) + (1 << d) for d in range(0, n + 1) if d != 1]
            entry.update({
                "mode": "dimension_formula_extrapolated_from_n_le_6",
                "min_price": min(prices),
                "achieves_am_gm": min(prices) == amgm,
            })
        res["uniform_U"][str(n)] = entry
        print("U n=%d min_price=%d mode=%s" %
              (n, entry["min_price"], entry["mode"]), flush=True)

    res["total_secs"] = round(time.time() - t0, 2)
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=2)
    print("WROTE " + OUT + " in %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
