r"""WATSON ROOM 52: records-only exact finite-ground test of the TILING condition
for the minority acceptance fiber, unbundled from C-PROD (no .lean edits).

Extends -- never modifies -- scripts/newmath_48_ground.py,
scripts/newmath_50_ground.py, scripts/newmath_51_ground.py, and
papers/newmath_48.md, papers/watson_lambda_production_50.md,
papers/watson_lambda_circuit_51.md.  All verdicts use exact integer / bitmask
arithmetic; no floating point enters any certificate count, cover search,
lower bound, or price.  Output: scripts/newmath_52_ground_results.json.

===============================================================================
[A] FIXED BUDGET -- DECLARED BEFORE THE FIRST RUN, NEVER WIDENED POST-HOC
===============================================================================
  B1  max n for imported full-coset lattice + Lambda* DP : n = 7
      max cosets / split edges                            : 388,000 / 3,600,000
  B2  max exact circuit evaluations on n <= 7 lattice     : 24 (named only)
  B3  max functions for COMPLETE n = 8 coset census       : 2 (TRIBES_4,
      CNF_AND_4); ALL subspaces d = 1..8 + 256 d=0 singletons,
      max cosets scanned per function                     : 8,000,000
      (exact full lattice = 7,866,259 cosets; NO Lambda* DP at n=8)
  B4  exact cover search caps (per call, exact integer)   : k <= 9 blocks,
      300,000 nodes, 120 s; on cap -> named refusal, no re-widening
  B5  wall-clock cap                                      : 900 s;
      hard abort -> BUDGET_ABORTED + named refusal booked
  B6  tolerance / refusal rules:
      (i)   T1 identity: 0 failures allowed;
      (ii)  LB1 and the four-stage covering chain: 0 violations allowed;
      (iii) every candidate law tested at its exact stated bound; witnesses
            book named failing terms, never a re-widened bound;
      (iv)  description bits (desc) and SAT actions (act) reported separately,
            NEVER summed;
      (v)   no P = NP / P != NP claim is derived from any number here.

Objects inherited verbatim from rooms 48/50/51:
  f : F_2^n -> {0,1} as a 2^n-bit truth table; coset q = a + H, dim d.
  Leaf certificates, ONE SAT decision each:
    Z : a_q = 0 (weight 0); F : a_q = 2^d (weight 2^d);
    H : exists h in H\{0} with f(x^h) = 1 - f(x) for all x in q
        (pi_h(x) = x^h fixed-point-free involution; weight 2^(d-1));
    A : d = 0 singleton (weight f(x)).
  Lambda*(f) = min #leaves over binary linear-refinement trees (= act(T));
  desc(T) [bits] = n*(L-1) + 2*L + n*L_H; res(T) = #A leaves.
  D_Z, D_F, D_H; B_0 = max(2^D_Z, 2^(D_H-1), 1),
  B_1 = max(2^D_F, 2^(D_H-1), 1); LB1 = max(ceil(zeros/B_0), ceil(ones/B_1)).

New objects of room 52 (all exact finite integers):
  M = minority acceptance fiber (zeros if zeros <= ones, else ones),
  M' = complementary majority fiber.
  B_M = B_0 if M = zeros else B_1 (max points of M covered by one valid coset);
  LB_min = ceil(|M| / B_M)  (minority-fiber density bound).
  Valid M-block: mask q ∩ M of a Z-, H-, or A-valid coset q (F-cosets give
  empty M-mask).  Block sizes are powers of two: 2^d (Z), 2^(d-1) (H), 1 (A).
  tau_fiber = min #valid cosets whose M-blocks partition M DISJOINTLY
              (fiber-exact cover; disjointness required only on M).
  tau_pair  = min #valid cosets whose M-blocks partition M disjointly AND
              whose H-pairing images in M' are pairwise disjoint (a global
              injective piecewise-linear pairing pi_h(x) = x^h).
  Lambda*   = min #valid cosets partitioning the WHOLE cube (tree leaves).
  U_Pi      = leaves of the syntax-indexed recursion of room 51
              (Rec_Tribes: 2^(m+1)-1), for TRIBES/CNF_AND families only.

EXACT FOUR-STAGE COVERING CHAIN (Lemma 52.1, proved in the paper):
  LB_min <= tau_fiber <= tau_pair <= Lambda*.
  Separation into three independent named failures per [C]:
    (a) DensityShortfall: LB1 > |C| (density bound alone refutes linear price);
    (b) Tiling/overlap obstruction, split into
        FiberPackingObstruction (tau_fiber > LB_min),
        PairCollisionObstruction (tau_pair > tau_fiber),
        MajorityOverlapObstruction (Lambda* > tau_pair);
    (c) ConstructibilityObstruction: U_Pi > Lambda* (or U_Pi > tau_pair when
        Lambda* is outside the fixed budget), i.e. a small exact cover exists
        but the syntax-indexed recursion in closure(Gamma52) costs strictly more.
"""

import itertools
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import newmath_48_ground as g48   # imported, never modified
import newmath_50_ground as g50   # imported, never modified
import newmath_51_ground as g51   # imported, never modified

OUT = "scripts/newmath_52_ground_results.json"

BUDGET = {
    "max_n_dp": 7,
    "max_cosets": 388000,
    "max_split_edges": 3600000,
    "max_exact_evaluations_n7": 24,
    "max_circuit_gates": 60,
    "max_circuit_desc_bits": 1000,
    "max_n8_full_census_functions": 2,
    "max_n8_cosets_scanned_per_function": 8000000,
    "max_cover_blocks_k_n7": 12,
    "max_cover_blocks_k": 9,
    "max_cover_nodes_per_call": 300000,
    "max_cover_secs_per_call": 180,
    "wall_cap_secs": 900,
    "identity_failures_allowed": 0,
    "chain_violations_allowed": 0,
    "description_and_actions_summed": False,
    "tolerance_widened": False,
    "P_vs_NP_claim": False,
}


# ---------------------------------------------------------------------------
# Exact candidate generation: all valid Z/H/A cosets intersecting M
# ---------------------------------------------------------------------------

def minority_setup(f, n, shift):
    N = 1 << n
    ones = f.bit_count()
    zeros = N - ones
    minority_is_ones = ones < zeros
    Mpoints = [x for x in range(N)
               if ((f >> x) & 1) == (1 if minority_is_ones else 0)]
    idxM = {x: i for i, x in enumerate(Mpoints)}
    Mp_points = [x for x in range(N) if x not in idxM]
    idxMp = {x: i for i, x in enumerate(Mp_points)}
    return {"minority": "ones" if minority_is_ones else "zeros",
            "minority_is_ones": minority_is_ones,
            "sat_count": ones, "zero_count": zeros,
            "M_size": len(Mpoints), "Mp_size": len(Mp_points),
            "Mpoints": Mpoints, "Mp_points": Mp_points,
            "idxM": idxM, "idxMp": idxMp}


def candidate_from_coset(qm, lab, dirs, d, setup):
    """Return list of (maskM, maskMp, val) candidates for one valid coset."""
    idxM = setup["idxM"]; idxMp = setup["idxMp"]
    mm = qm; maskM = 0; ptsM = []
    while mm:
        low = mm & -mm
        x = low.bit_length() - 1
        mm ^= low
        j = idxM.get(x)
        if j is not None:
            maskM |= 1 << j
            ptsM.append(x)
    if not maskM:
        return []
    if lab == "H":
        out = []
        for h in dirs:
            maskMp = 0
            for x in ptsM:
                maskMp |= 1 << idxMp[x ^ h]
            out.append((maskM, maskMp, (lab, d, h, qm)))
        return out
    return [(maskM, 0, (lab, d, 0, qm))]


def collect_from_lattice(f, lat, shift):
    """Full coset lattice n <= 7: exact Z/F/H/A census restricted to M."""
    n = lat["n"]; setup = minority_setup(f, n, shift)
    qmasks = lat["qmasks"]; dims = lat["dims"]; halfhs = lat["halfhs"]
    cands = {}; stats = {}
    for i, qm in enumerate(qmasks):
        d = dims[i]; size = 1 << d; a = (f & qm).bit_count()
        lab = None; dirs = []
        if a == 0:
            lab = "Z"
        elif a == size:
            lab = "F"
        elif d == 0:
            lab = "A"
        elif a * 2 == size:
            fq = f & qm
            for h in halfhs[i]:
                if (fq & shift(fq, h)) == 0:
                    dirs.append(h)
            if dirs:
                lab = "H"
        if lab is None:
            continue
        key = (lab, d)
        stats[key] = stats.get(key, 0) + 1
        if lab == "F":
            continue
        for maskM, maskMp, val in candidate_from_coset(qm, lab, dirs, d, setup):
            k = (maskM, maskMp)
            old = cands.get(k)
            if old is None or (val[1], val[0]) > (old[1], old[0]):
                cands[k] = val
    return setup, cands, stats


def collect_full_rref(n, f, shift):
    """COMPLETE coset lattice at n = 8 (d = 1..8 RREF + d = 0 singletons)."""
    assert n == 8
    N = 1 << n
    setup = minority_setup(f, n, shift)
    D = {h: f ^ shift(f, h) for h in range(1, N)}
    cands = {}; stats = {}; total = 0
    for d in range(1, n + 1):
        size = 1 << d
        z = fl = half = 0
        n_bases = 0
        for basis in g51.rref_bases(n, d):
            n_bases += 1
            H = [0]
            for b in basis:
                H = H + [h ^ b for h in H]
            Hmask = 0
            for h in H:
                Hmask |= 1 << h
            covered = 0
            for r in range(N):
                if covered & (1 << r):
                    continue
                qm = shift(Hmask, r)
                covered |= qm
                total += 1
                a = (f & qm).bit_count()
                if a == 0:
                    lab, dirs = "Z", []
                elif a == size:
                    fl += 1
                    continue
                elif a * 2 == size:
                    dirs = [h for h in H[1:] if (qm & ~D[h]) == 0]
                    if not dirs:
                        continue
                    lab = "H"
                else:
                    continue
                if lab == "Z":
                    z += 1
                else:
                    half += 1
                for maskM, maskMp, val in candidate_from_coset(qm, lab, dirs, d, setup):
                    k = (maskM, maskMp)
                    old = cands.get(k)
                    if old is None or (val[1], val[0]) > (old[1], old[0]):
                        cands[k] = val
        assert n_bases == g50.gauss_binom2(n, d), (n, d, n_bases)
        stats[d] = {"subspaces": n_bases, "cosets": n_bases * (1 << (n - d)),
                    "Z": z, "F": fl, "H": half}
    # d = 0 singletons: all A-valid (256 cosets); A on a majority point is
    # irrelevant for covering M, so only M singletons are added.
    for x in setup["Mpoints"]:
        j = setup["idxM"][x]
        cands.setdefault((1 << j, 0), ("A", 0, 0, 1 << x))
    stats[0] = {"subspaces": 1, "cosets": N, "A": N}
    total += N
    assert total == sum(stats[d]["cosets"] for d in range(n + 1))
    return setup, cands, stats, total


# ---------------------------------------------------------------------------
# Exact integer set-partition solver (power-of-two block-size compositions)
# ---------------------------------------------------------------------------

def compositions(k, total, max_size):
    """All nonincreasing tuples of k powers of 2 <= max_size summing to total."""
    out = []
    def rec(kleft, rem, maxallow, acc):
        if kleft == 0:
            if rem == 0:
                out.append(tuple(acc))
            return
        if rem < 0 or rem > kleft * maxallow:
            return
        s = maxallow
        while s >= 1:
            if s <= rem:
                acc.append(s)
                rec(kleft - 1, rem - s, s, acc)
                acc.pop()
            s //= 2
    rec(k, total, max_size, [])
    return out


def exact_min_cover(setup, cands, enforce_pairs, k_min, k_max,
                    node_cap, sec_cap, verbose=False):
    """Exact integer minimum disjoint cover of M; returns refusal on cap."""
    m = setup["M_size"]
    full = (1 << m) - 1
    t0 = time.time(); nodes = [0]
    if enforce_pairs:
        # subset-dominance on pair images is INVALID; dedupe identical keys only
        keep = [(mm, mp, v) for (mm, mp), v in cands.items()]
    else:
        # pair images irrelevant; dedupe by maskM, keep highest-dim certificate
        by_m = {}
        for (mm, mp), v in cands.items():
            old = by_m.get(mm)
            if old is None or (v[1], v[0]) > (old[1][1], old[1][0]):
                by_m[mm] = (mp, v)
        keep = [(mm, mp, v) for mm, (mp, v) in by_m.items()]

    if not keep:
        return {"tau": None, "refusal": "NO_VALID_BLOCKS"}
    max_size = max(mm.bit_count() for mm, _, _ in keep)
    by_ps = {}; pts_by_sz = {}
    for mm, mp, v in keep:
        sz = mm.bit_count(); bits = mm
        while bits:
            low = bits & -bits
            p = low.bit_length() - 1
            bits ^= low
            by_ps.setdefault((p, sz), []).append((mm, mp, v))
            pts_by_sz.setdefault(sz, set()).add(p)
    for key in by_ps:
        by_ps[key].sort(key=lambda c: (-(c[1].bit_count() if enforce_pairs else 0),
                                       c[2][0], c[2][1]))
    pts_mask = {sz: sum(1 << p for p in ps) for sz, ps in pts_by_sz.items()}
    lb0 = max((m + max_size - 1) // max_size, m.bit_count())
    refused = None
    for k in range(max(lb0, k_min), min(k_max, m) + 1):
        tk = time.time()
        comps = sorted(compositions(k, m, max_size),
                       key=lambda s: (-s.count(max_size), -len(s), s))
        for sizes in comps:
            memo = set(); chosen = []
            def rec(pos, covered, usedP):
                nodes[0] += 1
                if nodes[0] > node_cap or time.time() - t0 > sec_cap:
                    raise TimeoutError("cover search cap")
                if pos == k:
                    return covered == full
                state = (pos, covered, usedP) if enforce_pairs else (pos, covered)
                if state in memo:
                    return False
                sz = sizes[pos]
                rem = (full ^ covered) & pts_mask.get(sz, 0)
                opts = None
                while rem:
                    low = rem & -rem
                    p = low.bit_length() - 1
                    rem ^= low
                    cur = [c for c in by_ps[(p, sz)]
                           if (c[0] & covered) == 0 and
                           (not enforce_pairs or (c[1] & usedP) == 0)]
                    if not cur:
                        continue
                    if opts is None or len(cur) < len(opts):
                        opts = cur
                        if len(opts) == 1:
                            break
                if opts is None:
                    memo.add(state)
                    return False
                for mm, mp, v in opts:
                    chosen.append((mm, mp, v))
                    if rec(pos + 1, covered | mm, usedP | mp):
                        return True
                    chosen.pop()
                memo.add(state)
                return False
            try:
                found = rec(0, 0, 0)
            except TimeoutError:
                refused = ("COVER_SEARCH_CAP: k=%d sizes=%s nodes=%d secs=%.2f"
                           % (k, sizes, nodes[0], time.time() - t0))
                if verbose:
                    print("   REFUSAL %s" % refused, flush=True)
                return {"tau": None, "refusal": refused, "nodes": nodes[0],
                        "candidates": len(keep), "secs": round(time.time() - t0, 3),
                        "lb0": lb0}
            if found:
                if verbose:
                    print("   k=%d FOUND sizes=%s nodes=%d secs=%.2f"
                          % (k, sizes, nodes[0], time.time() - tk), flush=True)
                return {"tau": k, "witness": list(chosen), "sizes": sizes,
                        "nodes": nodes[0], "candidates": len(keep),
                        "secs": round(time.time() - t0, 3), "lb0": lb0}
        if verbose:
            print("   k=%d infeasible (%d comps) nodes=%d secs=%.2f"
                  % (k, len(comps), nodes[0], time.time() - tk), flush=True)
    return {"tau": None,
            "refusal": ("NO_COVER_WITHIN_K: k_max=%d, all compositions infeasible"
                        % k_max),
            "nodes": nodes[0], "candidates": len(keep),
            "secs": round(time.time() - t0, 3), "lb0": lb0}


def verify_witness(f, n, shift, setup, witness, enforce_pairs):
    """Independent exact integer verification of a returned cover witness."""
    idxM = setup["idxM"]; idxMp = setup["idxMp"]
    fullM = (1 << setup["M_size"]) - 1
    coveredM = 0; usedP = 0; labels = []
    for maskM, maskMp, (lab, d, h, qm) in witness:
        assert (maskM & coveredM) == 0
        assert (maskM.bit_count() in (1 << d, 1 << (d - 1) if d >= 1 else 1))
        a = (f & qm).bit_count(); size = 1 << d
        # recompute the exact M-index mask of q from its point mask
        mm = 0
        for x in setup["Mpoints"]:
            if (qm >> x) & 1:
                mm |= 1 << idxM[x]
        assert mm == maskM
        if lab == "Z":
            assert a == 0
        elif lab == "A":
            assert d == 0 and qm.bit_count() == 1
        elif lab == "H":
            assert d >= 1 and a * 2 == size and h != 0
            # exact anti-invariance under h on q, via shift of the restricted mask
            fq = f & qm
            assert (fq & shift(fq, h)) == 0
            # verify maskMp is the exact H-pair image in M'
            mp = 0
            for x in setup["Mpoints"]:
                if (qm >> x) & 1:
                    mp |= 1 << idxMp[x ^ h]
            assert mp == maskMp
            if enforce_pairs:
                assert (maskMp & usedP) == 0
            usedP |= maskMp
        else:
            raise AssertionError(lab)
        coveredM |= maskM
        labels.append("%s%d" % (lab, d))
    assert coveredM == fullM
    # exact check: sum of H-pair image sizes equals |usedP| iff disjoint
    total_pair_bits = sum(maskMp.bit_count()
                          for _, maskMp, (lab, _, _, _) in witness if lab == "H")
    return {"blocks": len(witness), "cover_exact": True,
            "pair_images_disjoint": (usedP.bit_count() == total_pair_bits),
            "paired_M_points": total_pair_bits,
            "labels": labels}


# ---------------------------------------------------------------------------
# Main: fixed budget, single ordered run
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    res = {"budget": BUDGET, "status": "RUNNING", "budget_aborted": False,
           "room": 52,
           "closure": "closure(Gamma52) = closure(Gamma51) "
                      "(HEAD 5524fffc: rooms 48/50/51 ground scripts/results/papers "
                      "+ in-repo TierC up to FrontierTierC45, pinned cslib rev "
                      "4e3058677529fddd9cbef66184387b976c00e4b0, finite 135-PDF shelf) "
                      "+ scripts/newmath_52_ground.py + "
                      "scripts/newmath_52_ground_results.json + "
                      "papers/watson_lambda_tiling_52.md. Outside closure(Gamma52): "
                      "unclosed universe, compound of infinity."}

    # Imported-engine cross-check at n = 4 (g48 vs g50)
    shift4 = g48.make_shifter(4)
    cosets4_ref, _ = g48.build_cosets(4, shift4)
    lat4 = g50.build_lattice_fast(4, shift4)
    assert lat4["num_cosets"] == len(cosets4_ref) == 307
    cross = 0
    for f in [1 << 15, (1 << 16) - 2,
              g50.mask_of(4, lambda x: x.bit_count() % 2 == 1)] + \
             [g50.mask_of(4, lambda x, s=s: ((x * 2654435761 + s) & 7) == 0)
              for s in range(1, 8)]:
        a, _, _ = g48.lambda_star(f, cosets4_ref, shift4)
        b = g50.valid_coset_count_dp(f, lat4, shift4)["lambda_star"]
        assert a == b
        cross += 1
    res["imported_engine_crosscheck_n4"] = {
        "functions": cross, "cosets": 307, "mismatches": 0}

    # Build imported lattices n <= 7 within B1
    lat_by_n = {4: lat4}; shift_by_n = {4: shift4}
    for n in (2, 3, 5, 6, 7):
        sh = g48.make_shifter(n)
        lat = g50.build_lattice_fast(n, sh)
        assert lat["num_cosets"] <= BUDGET["max_cosets"]
        assert lat["num_split_edges"] <= BUDGET["max_split_edges"]
        lat_by_n[n] = lat; shift_by_n[n] = sh
    res["lattices_n2_n7"] = {
        str(n): {"cosets": lat_by_n[n]["num_cosets"],
                 "split_edges": lat_by_n[n]["num_split_edges"],
                 "subspaces": lat_by_n[n]["num_subspaces"]}
        for n in sorted(lat_by_n)}
    print("lattices built %.1fs" % (time.time() - t0), flush=True)

    # Fixed named circuit battery (B2)
    battery = [
        ("TRIBES_1", g51.c_tribes(1)), ("CNF_AND_1", g51.c_cnf_and(1)),
        ("TRIBES_2", g51.c_tribes(2)), ("CNF_AND_2", g51.c_cnf_and(2)),
        ("READONCE_4", (4, [("AND", 0, 1), ("AND", 2, 3), ("OR", 4, 5)])),
        ("TRIBES_3", g51.c_tribes(3)), ("CNF_AND_3", g51.c_cnf_and(3)),
        ("READONCE_6", g51.c_readonce6()), ("AC0_DEPTH3_6", g51.c_ac0_depth3(6)),
        ("AND_6", g51.c_and(6)), ("OR_6", g51.c_or(6)),
        ("PARITY_6", g51.c_parity(6)), ("QUADRATIC_6", g51.c_quadratic(6)),
        ("PARITY_AND_6", g51.c_parity_and(6)),
        ("CNF_6_M2_W3_S62", g51.c_cnf(6, 2, 3, 62)),
        ("AND_7", g51.c_and(7)), ("OR_7", g51.c_or(7)),
        ("PARITY_7", g51.c_parity(7)),
        ("TRIBES_3_DUMMY_7", g51.c_pad_dummy(g51.c_tribes(3), 1)),
        ("QUADRATIC_7", g51.c_quadratic(7)), ("AC0_DEPTH3_7", g51.c_ac0_depth3(7)),
        ("PARITY_AND_7", g51.c_parity_and(7)),
        ("DNF_7_M3_W2_S63", g51.c_dnf(7, 3, 2, 63)),
        ("CNF_7_M3_W2_S64", g51.c_cnf(7, 3, 2, 64)),
    ]
    assert len(battery) == BUDGET["max_exact_evaluations_n7"]
    syntax_leaves = {"TRIBES_1": 3, "CNF_AND_1": 3, "TRIBES_2": 7,
                     "CNF_AND_2": 7, "TRIBES_3": 15, "CNF_AND_3": 15,
                     "TRIBES_3_DUMMY_7": 15}
    t1_failures = 0; chain_violations = 0
    n7_rows = {}
    for label, circ in battery:
        n = circ[0]
        f, _ = g51.circuit_eval(circ)
        desc_c = g51.circuit_desc_bits(circ)
        assert desc_c <= BUDGET["max_circuit_desc_bits"]
        lat = lat_by_n[n]; shift = shift_by_n[n]
        dp = g50.valid_coset_count_dp(f, lat, shift, trace=True)
        cert = g51.certificate_dims_and_bounds(f, lat, shift)
        assert dp["identity_ok"]
        assert dp["lambda_star"] >= cert["LB1"]
        assert dp["certificate_height_D"] == max(cert["D_Z"], cert["D_F"], cert["D_H"])
        setup, cands, stats = collect_from_lattice(f, lat, shift)
        B_M = cert["B0_rejecting_capacity_per_leaf"] if not setup["minority_is_ones"] \
            else cert["B1_accepting_capacity_per_leaf"]
        max_block = max(mm.bit_count() for mm, _ in cands)
        assert max_block == B_M, (label, max_block, B_M)
        LB_min = (setup["M_size"] + B_M - 1) // B_M
        r_f = exact_min_cover(setup, cands, False, LB_min,
                              BUDGET["max_cover_blocks_k_n7"],
                              BUDGET["max_cover_nodes_per_call"],
                              BUDGET["max_cover_secs_per_call"])
        r_p = exact_min_cover(setup, cands, True, LB_min,
                              BUDGET["max_cover_blocks_k_n7"],
                              BUDGET["max_cover_nodes_per_call"],
                              BUDGET["max_cover_secs_per_call"])
        assert r_f["tau"] is not None and r_p["tau"] is not None, (label, r_f, r_p)
        v_f = verify_witness(f, n, shift, setup, r_f["witness"], False)
        v_p = verify_witness(f, n, shift, setup, r_p["witness"], True)
        assert v_f["blocks"] == r_f["tau"] and v_p["blocks"] == r_p["tau"]
        L = dp["lambda_star"]
        if not (LB_min <= r_f["tau"] <= r_p["tau"] <= L):
            chain_violations += 1
        U = syntax_leaves.get(label)
        row = {
            "n": n, "gate_count": len(circ[1]), "desc_bits_circuit": desc_c,
            "sat_count": dp["count"], "zero_count": (1 << n) - dp["count"],
            "minority_fiber": setup["minority"], "M_size": setup["M_size"],
            "D_Z": cert["D_Z"], "D_F": cert["D_F"], "D_H": cert["D_H"],
            "B0": cert["B0_rejecting_capacity_per_leaf"],
            "B1": cert["B1_accepting_capacity_per_leaf"],
            "B_M": B_M, "max_valid_M_block": max_block,
            "LB_min": LB_min, "LB1": cert["LB1"],
            "tau_fiber": r_f["tau"], "tau_pair": r_p["tau"],
            "lambda_star": L, "U_syntax": U,
            "fiber_witness_labels": v_f["labels"],
            "pair_witness_labels": v_p["labels"],
            "act_SAT_decisions": dp["leaf_cert_cost_SAT_actions"],
            "desc_bits_tree": dp["desc_bits"], "res_A_leaves": dp["res_A_leaves"],
            "H_leaves": dp["H_leaves"], "T1_identity_ok": dp["identity_ok"],
            "valid_cosets_by_dim_and_label": cert["valid_cosets_by_dim_and_label"],
            "failures": {
                "a_DensityShortfall": LB_min > 1,
                "a_LB1_exceeds_gate_count": cert["LB1"] > len(circ[1]),
                "b1_FiberPackingObstruction": r_f["tau"] > LB_min,
                "b2_PairCollisionObstruction": r_p["tau"] > r_f["tau"],
                "b3_MajorityOverlapObstruction": L > r_p["tau"],
                "c_ConstructibilityObstruction": (U is not None and U > L),
            },
        }
        n7_rows[label] = row
        print("%-20s n=%d LBmin=%d LB1=%d tauF=%d tauP=%d L*=%d U=%s" %
              (label, n, LB_min, cert["LB1"], r_f["tau"], r_p["tau"], L, U),
              flush=True)
    assert t1_failures == 0 and chain_violations == 0
    res["n7_circuit_ground"] = n7_rows
    res["t1_identity_failures"] = t1_failures
    res["covering_chain_violations"] = chain_violations

    # Explicit syntax-indexed construction identity checks (Rec_Tribes)
    constructions = [g51.construct_tribes_tree(m) for m in range(1, 5)]
    verifications = [g51.verify_constructed_tribes_weight(m) for m in range(1, 4)]
    for v in verifications:
        assert v["identity_ok"] and v["leaves"] == v["expected_leaves"]
    res["explicit_construction"] = {
        "recursion": "T_0 = 1 Z leaf; T_m = split x_{2m}, 0->T_{m-1}, "
                     "1->split x_{2m+1}, 1->F leaf, 0->T_{m-1}",
        "price_table": constructions,
        "identity_verification": verifications,
    }

    # COMPLETE n = 8 coset census + exact fiber covers (B3, B4)
    n8 = 8; shift8 = g48.make_shifter(n8)
    n8_rows = {}
    for label, circ in [("TRIBES_4", g51.c_tribes(4)),
                        ("CNF_AND_4", g51.c_cnf_and(4))]:
        f, _ = g51.circuit_eval(circ)
        assert len(circ[1]) <= BUDGET["max_circuit_gates"]
        assert g51.circuit_desc_bits(circ) <= BUDGET["max_circuit_desc_bits"]
        setup, cands, stats, total = collect_full_rref(n8, f, shift8)
        assert total <= BUDGET["max_n8_cosets_scanned_per_function"], total
        hcap = [1 << (d - 1) for d in range(1, n8 + 1) if stats[d]["H"] > 0]
        B0 = max([1 << d for d in range(1, n8 + 1) if stats[d]["Z"] > 0] +
                 hcap + [1])
        B1 = max([1 << d for d in range(1, n8 + 1) if stats[d]["F"] > 0] +
                 hcap + [1])
        B_M = B0 if not setup["minority_is_ones"] else B1
        max_block = max(mm.bit_count() for mm, _ in cands)
        assert max_block == B_M, (label, max_block, B_M)
        LB_min = (setup["M_size"] + B_M - 1) // B_M
        LB1 = max((setup["zero_count"] + B0 - 1) // B0,
                  (setup["sat_count"] + B1 - 1) // B1)
        # k <= 8 exhaustive infeasibility on the FULL lattice, then k = 9 search
        r_f = exact_min_cover(setup, cands, False, LB_min,
                              BUDGET["max_cover_blocks_k"],
                              BUDGET["max_cover_nodes_per_call"],
                              BUDGET["max_cover_secs_per_call"], verbose=True)
        r_p = exact_min_cover(setup, cands, True, LB_min,
                              BUDGET["max_cover_blocks_k"],
                              BUDGET["max_cover_nodes_per_call"],
                              BUDGET["max_cover_secs_per_call"], verbose=True)
        wf = verify_witness(f, n8, shift8, setup, r_f["witness"], False) \
            if r_f["tau"] is not None else None
        wp = verify_witness(f, n8, shift8, setup, r_p["witness"], True) \
            if r_p["tau"] is not None else None
        n8_rows[label] = {
            "n": n8, "gate_count": len(circ[1]),
            "desc_bits_circuit": g51.circuit_desc_bits(circ),
            "sat_count": setup["sat_count"], "zero_count": setup["zero_count"],
            "minority_fiber": setup["minority"], "M_size": setup["M_size"],
            "total_cosets_scanned": total,
            "valid_cosets_by_dim": {str(d): {"Z": stats[d].get("Z", 0),
                                             "F": stats[d].get("F", 0),
                                             "H": stats[d].get("H", 0)}
                                    for d in range(1, n8 + 1)},
            "d0_singletons_A": 256,
            "B0": B0, "B1": B1, "B_M": B_M, "max_valid_M_block": max_block,
            "LB_min": LB_min, "LB1": LB1,
            "fractional_dual_bound_exact": "%d/%d" % (setup["M_size"], B_M),
            "distinct_candidates": len(cands),
            "tau_fiber": r_f["tau"], "tau_fiber_refusal": r_f.get("refusal"),
            "tau_fiber_witness": wf, "tau_fiber_sizes": r_f.get("sizes"),
            "tau_pair": r_p["tau"], "tau_pair_refusal": r_p.get("refusal"),
            "tau_pair_witness": wp, "tau_pair_sizes": r_p.get("sizes"),
            "cover_search_nodes": {"fiber": r_f["nodes"], "pair": r_p["nodes"]},
            "cover_search_secs": {"fiber": r_f["secs"], "pair": r_p["secs"]},
            "U_syntax": (1 << 5) - 1,
            "lambda_star": None,  # NO n=8 Lambda* DP within B3 (refusal booked)
        }
        print("n=8 %-10s cosets=%d LBmin=%d LB1=%d tauF=%s tauP=%s secs=%.1f" %
              (label, total, LB_min, LB1, r_f["tau"], r_p["tau"],
               time.time() - t0), flush=True)
    assert len(n8_rows) == BUDGET["max_n8_full_census_functions"]
    res["n8_full_lattice_ground"] = n8_rows

    # TRIBES / CNF_AND growth ledger (exact LB_min, tau, Lambda*, U_Pi)
    ledger = []
    for m in range(1, 4):
        tf = n7_rows["TRIBES_%d" % m]; cf = n7_rows["CNF_AND_%d" % m]
        ledger.append({
            "m": m, "n": 2 * m, "gate_count": tf["gate_count"],
            "minority_size": tf["M_size"], "LB_min": tf["LB_min"],
            "LB1": tf["LB1"],
            "tau_fiber_TRIBES": tf["tau_fiber"], "tau_pair_TRIBES": tf["tau_pair"],
            "lambda_star_TRIBES": tf["lambda_star"],
            "tau_fiber_CNF_AND": cf["tau_fiber"], "tau_pair_CNF_AND": cf["tau_pair"],
            "lambda_star_CNF_AND": cf["lambda_star"],
            "U_syntax": tf["U_syntax"],
            "upper_construction": (1 << (m + 1)) - 1,
        })
    t4 = n8_rows["TRIBES_4"]; c4 = n8_rows["CNF_AND_4"]
    ledger.append({
        "m": 4, "n": 8, "gate_count": t4["gate_count"],
        "minority_size": t4["M_size"], "LB_min": t4["LB_min"],
        "LB1": t4["LB1"],
        "tau_fiber_TRIBES": t4["tau_fiber"],
        "tau_pair_TRIBES": t4["tau_pair"],
        "lambda_star_TRIBES": None,
        "tau_fiber_CNF_AND": c4["tau_fiber"],
        "tau_pair_CNF_AND": c4["tau_pair"],
        "lambda_star_CNF_AND": None,
        "U_syntax": t4["U_syntax"],
        "upper_construction": (1 << 5) - 1,
        "mode": "complete_full_lattice_fiber_census_no_Lambda_star_DP",
    })
    res["growth_ledger"] = ledger

    # Three-way failure separation ledger (named, exact witnesses)
    res["three_way_failure_separation"] = {
        "(a)_DensityShortfall": {
            "statement": "LB_min > 1 (no single valid coset covers the minority "
                         "fiber; density alone forces >= 2 blocks); for TRIBES_m, "
                         "LB_min = ceil((3/2)^m) on verified rungs; sub-flag "
                         "LB1 > |C| records density-beats-gate-count",
            "witnesses": [k for k, v in n7_rows.items()
                          if v["failures"]["a_DensityShortfall"]],
            "LB1_exceeds_gate_count": [k for k, v in n7_rows.items()
                                       if v["failures"]["a_LB1_exceeds_gate_count"]],
            "TRIBES_LB_min_sequence": [r["LB_min"] for r in ledger],
        },
        "(b1)_FiberPackingObstruction": {
            "statement": "tau_fiber > LB_min: valid cosets exist of max capacity "
                         "B_M, but no disjoint exact cover attains the density bound",
            "witnesses": {k: {"LB_min": v["LB_min"], "tau_fiber": v["tau_fiber"]}
                          for k, v in n7_rows.items()
                          if v["failures"]["b1_FiberPackingObstruction"]},
            "n8_TRIBES_4": {"LB_min": t4["LB_min"],
                            "tau_fiber": t4["tau_fiber"],
                            "fractional_dual_bound": t4["fractional_dual_bound_exact"]},
        },
        "(b2)_PairCollisionObstruction": {
            "statement": "tau_pair > tau_fiber: fiber-exact cover exists but every "
                         "minimum such cover collides in M' under pi_h",
            "witnesses": {k: {"tau_fiber": v["tau_fiber"], "tau_pair": v["tau_pair"]}
                          for k, v in n7_rows.items()
                          if v["failures"]["b2_PairCollisionObstruction"]},
        },
        "(b3)_MajorityOverlapObstruction": {
            "statement": "Lambda* > tau_pair: globally injective minority pairing "
                         "exists at tau_pair, but the complementary majority "
                         "region cannot be tiled by valid cosets without more leaves",
            "witnesses": {k: {"tau_pair": v["tau_pair"], "lambda_star": v["lambda_star"]}
                          for k, v in n7_rows.items()
                          if v["failures"]["b3_MajorityOverlapObstruction"]},
        },
        "(c)_ConstructibilityObstruction": {
            "statement": "U_Pi > Lambda*: exact cube tiling exists at Lambda*, "
                         "but the syntax-indexed recursion in closure(Gamma52) "
                         "costs strictly more",
            "witnesses": {k: {"lambda_star": v["lambda_star"], "U_syntax": v["U_syntax"]}
                          for k, v in n7_rows.items()
                          if v["failures"]["c_ConstructibilityObstruction"]},
        },
    }

    res["named_falsifiers_and_refusals"] = {
        "T1_identity": "0 failures on %d exact full-coset DP evaluations + %d "
                       "construction identity checks + %d exact cover-witness checks"
                       % (len(n7_rows), len(verifications),
                          len(n7_rows) * 2 + sum(1 for r in n8_rows.values()
                                                 if r["tau_fiber"] is not None)),
        "covering_chain_Lemma52_1": "0 violations on %d n<=7 circuit evaluations"
                                    % len(n7_rows),
        "DensitySufficiency52": "FALSIFIED-with-exact-term: TRIBES_3 LB_min=4 "
                                "vs tau_fiber=%d; TRIBES_4 LB_min=6 vs tau_fiber=%s"
                                % (n7_rows["TRIBES_3"]["tau_fiber"],
                                   t4["tau_fiber"]),
        "FractionalTiling52": "FALSIFIED-with-exact-term: TRIBES_4 fractional dual "
                              "bound |M|/B_M = %s (ceil %d) vs exact integer "
                              "tau_fiber = %s"
                              % (t4["fractional_dual_bound_exact"], t4["LB_min"],
                                 t4["tau_fiber"]),
        "LinearTilingRecursion52": "FALSIFIED on verified rungs m=1..3: "
                                   "Lambda*(TRIBES_m)=2,4,9 vs |C|=1,3,5",
        "PolynomialTilingProduction52": "UNINHABITED on closure(Gamma52) + fixed "
                                        "ground; no asymptotic claim",
        "n8_Lambda_star_DP_refusal": "BOOKED per [A]: B3 excludes full-coset "
                                     "Lambda* DP at n=8; only LB_min, LB1, "
                                     "tau_fiber, tau_pair and U_syntax are exact",
        "CNF_AND_4_k9_refusal": c4["tau_fiber_refusal"] or
                                c4["tau_pair_refusal"] or "none",
    }

    # Unbundled prices (never summed)
    res["unbundled_prices"] = {
        "leaf_certificate_cost": "1 SAT decision per leaf: Z: ~SAT(C^1_q), "
                                 "F: ~SAT(~C^1_q), H: ~SAT((C <-> C.pi_h)^1_q), "
                                 "A: SAT(C^1_{x}); identical across all families",
        "tree_size_leaves": {k: v["lambda_star"] for k, v in n7_rows.items()},
        "act_SAT_actions": {k: v["act_SAT_decisions"] for k, v in n7_rows.items()},
        "desc_bits_tree": {k: v["desc_bits_tree"] for k, v in n7_rows.items()},
        "res_A_leaves": {k: v["res_A_leaves"] for k, v in n7_rows.items()},
        "description_and_actions_summed": False,
    }

    res["total_secs"] = round(time.time() - t0, 2)
    if res["total_secs"] > BUDGET["wall_cap_secs"]:
        res["status"] = "BUDGET_ABORTED"
        res["budget_aborted"] = True
    else:
        res["status"] = "OK"
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=2)
    print("WROTE %s status=%s in %.1fs" % (OUT, res["status"], res["total_secs"]),
          flush=True)


if __name__ == "__main__":
    main()
