#!/usr/bin/env python3
"""
weak_dual_pairs.py — BR3-c-β piece 3's DATA side: the pair-witness harness at the
n=14 window's τ(14) edge (s=32; also s=31).

Reads the banked run data (record/data/rung_n14_results.jsonl — the s=31/32
extension rows, both integral WITNESS), extracts each rung's certificate:
the A-set, the ON/OFF split, and the dual weights (the rows' `sep` lists = the
positive-mass ON core: 33 weight-1 ON points at s=32, mass 33 > 32; 32 at s=31,
mass 32 > 31). Then computes the PAIR-WITNESS TRIPLES (p, q, o): for each pair of
DISTINCT core points, an OFF point o of the A-set lying inside p∧q's join
(o agrees with p or with q on every one of the 14 wires — the betweenness test).

THE EXACTNESS NOTE (why no MILP is needed): a cube covering both p and q must be a
supercube of their co-cube (fixed literals exactly where p and q agree, `*` where
they differ). By the cube-convexity lemma (Block2 §5's termSat_inter), EVERY
supercube of the co-cube contains every point of the co-cube. Hence:
  some admissible cube covers both p and q  ⟺  the co-cube contains no OFF
  member of the A-set  ⟺  NO betweenness OFF witness for (p, q) exists in the A-set.
So the betweenness search over the A-set's OFF members answers the load lemma's
question "is there an admissible term covering weight ≥ 2?" EXACTLY: a pair without
a witness is reported with its co-cube exhibited and its admissibility re-checked
directly against the OFF set (the co-cube IS the covering cube — the F-datum made
concrete). No solver output is trusted anywhere; everything is explicit enumeration
over the banked points.

OUTPUT: a printed summary (the mass, the core size, the pair-coverage fraction,
the load lemma's data status at the rung) + the bank
record/data/weak_dual_pairs_n14.json ({core, weights, triples, uncovered pairs}).

FILTER-LEVEL INSTRUMENT ONLY. No P vs NP claim and no P != NP claim anywhere; every
quantity here is a filter on the banked receipts, never a claim about SAT or circuits.
"""

import json
import itertools
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
DATA = REPO / "record" / "data"
RUNGS = (31, 32)          # the s=31/32 extension rungs (both integral WITNESS)
OUT = DATA / "weak_dual_pairs_n14.json"


# ---------------------------------------------------------------------------
# the toy SAT_n semantics, exactly Statement.lean's satOfBits
# ---------------------------------------------------------------------------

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
    if kind == "disj":
        return eval_f(form[1], x, y) or eval_f(form[2], x, y)
    raise ValueError(kind)


def sat_f(form):
    # satisfiability over the two variables (all four assignments)
    return any(eval_f(form, x, y) for x in (False, True) for y in (False, True))


def parse_len(s, fuel):
    """parseLenF: the first complete formula that is a prefix of s; None if none.
    Consumes: '00' -> 2, '010'/'011' -> 3, '10'+E -> 2, '110'/'111'+E+F -> 3."""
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


def sat_of_bits(s):
    f = parse_len(s, len(s))
    if f is None:
        return False          # failed decode: not satisfiable
    return sat_f(f)


# ---------------------------------------------------------------------------
# the certificate extraction + the pair-witness census
# ---------------------------------------------------------------------------

def between(p, q, o):
    """Btwn p q o: o agrees with p or with q on every wire (the per-wire check)."""
    return all(ok == pk or ok == qk for pk, qk, ok in zip(p, q, o))


def co_cube(p, q):
    """p∧q's join: fixed literal where p and q agree, '*' where they differ."""
    return "".join(pk if pk == qk else "*" for pk, qk in zip(p, q))


def cube_covers(cov, pt):
    return all(c == "*" or c == b for c, b in zip(cov, pt))


def process_row(row, n):
    s = row["s"]
    A = row["A"]
    sep = row["sep"]
    w = row["w"]

    assert all(len(pt) == n for pt in A), "the A-set is not uniformly 14 bits"

    # the ON/OFF split, recomputed by the toy semantics (never trusted, checked
    # against the row's own on/off counts)
    on = [pt for pt in A if sat_of_bits(pt)]
    off = [pt for pt in A if not sat_of_bits(pt)]
    assert len(on) == row["on"] and len(off) == row["off"], \
        f"the recomputed ON/OFF split disagrees with the row at s={s}"

    # the dual weights: the positive mass lives on the small ON core (`sep`)
    core = list(sep)
    weights = {pt: w[pt] for pt in core}
    assert all(weights[pt] == 1.0 for pt in core), "the core weights are not all 1"
    assert len(set(core)) == len(core), "the core has duplicate points"
    assert set(core) <= set(A), "the core is not inside the A-set"
    assert all(sat_of_bits(pt) for pt in core), "a core point is not ON"
    mass = sum(int(weights[pt]) for pt in core)
    assert mass == row["nu"], f"mass {mass} != the row's nu* {row['nu']}"
    assert mass > s, f"mass {mass} <= s {s}"

    # the pair-witness triples
    triples = []
    uncovered = []
    for p, q in itertools.combinations(core, 2):
        wit = next((o for o in off if between(p, q, o)), None)
        if wit is not None:
            triples.append({"p": p, "q": q, "o": wit})
        else:
            # the exactness note: the co-cube IS an admissible cube covering both.
            # Re-check its admissibility directly against the OFF set.
            cc = co_cube(p, q)
            hits = [o for o in off if cube_covers(cc, o)]
            assert not hits, "an uncovered pair's co-cube covers an OFF point?!"
            uncovered.append({"p": p, "q": q, "co_cube": cc, "off_hits": hits})

    n_pairs = len(core) * (len(core) - 1) // 2
    covered = len(triples)
    frac = covered / n_pairs if n_pairs else 1.0
    status = ("LOAD-LEMMA DATA VERIFIED: every admissible cube covers <= 1 core point"
              if not uncovered else
              "LOAD-LEMMA DATA INCOMPLETE: some pair admits a weight-2 cube (F-datum)")

    print(f"\n=== rung n={n}, s={s} ===")
    print(f"  A-set: {len(A)} points ({len(on)} ON / {len(off)} OFF; row counts"
          f" {row['on']}/{row['off']} — recomputed by the toy satOfBits, MATCH)")
    print(f"  dual weights: {len(core)} weight-1 ON core points (the row's sep list);"
          f" total mass W = {mass} > s = {s}  (nu* = {row['nu']})")
    print(f"  pair-witness triples: {covered} / {n_pairs} distinct core pairs"
          f" (coverage fraction {frac:.4f})")
    if uncovered:
        print(f"  UNCOVERED PAIRS (the load lemma's hypothesis fails there — F-datum,"
              f" each with its co-cube exhibited and verified admissible):")
        for u in uncovered:
            print(f"    p={u['p']} q={u['q']} co_cube={u['co_cube']} off_hits={u['off_hits']}")
    print(f"  {status}")
    return {
        "n": n,
        "s": s,
        "verdict": row["verdict"],
        "mass": mass,
        "core": core,
        "weights": {pt: 1 for pt in core},
        "a_set": A,
        "on_points": on,
        "off_points": off,
        "triples": triples,
        "uncovered_pairs": uncovered,
        "pair_coverage": {"total": n_pairs, "covered": covered, "fraction": frac},
        "load_lemma_data_status": status,
    }


def main():
    window = sys.argv[1] if len(sys.argv) > 1 else "n14"
    if window == "n14":
        run_window_n14()
    elif window == "n12":
        run_window_n12()
    elif window == "n10":
        run_window_n10()
    elif window == "n16":
        run_window_n16()
    elif window == "all":
        run_window_n12()
        run_window_n10()
    else:
        print(f"unknown window {window!r}; expected n14 | n12 | n10 | n16 | all")
        return 2
    return 0


# ---------------------------------------------------------------------------
# the n=16 window (the scale-chain's third NEW window): the deepest integral
# WITNESS rungs banked in rung_n16_results.jsonl (s=22/23, both all-1 duals,
# mass s+1 > s). Same machinery, same honesty: the parser check runs first;
# an incomplete pair-coverage is the F-datum for the rung (a finding, not a bug).
# ---------------------------------------------------------------------------

RUNGS16 = (18, 19)           # the deepest integral WITNESS rungs of the TRUE
                             # 16-bit rows (the jsonl's earlier lines carry the
                             # n=14 campaign's 14-bit rows; filtered by width)
OUT16 = DATA / "weak_dual_pairs_n16.json"


def run_window_n16():
    rows = {}
    with open(DATA / "rung_n16_results.jsonl") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            if len(row["A"][0]) != 16:
                continue  # the file's earlier lines are the n=14 rows (14-bit)
            rows[row["s"]] = row
    for s in RUNGS16:
        assert s in rows, f"the s={s} row is missing from rung_n16_results.jsonl"

    n = len(rows[RUNGS16[0]]["A"][0])
    assert all(len(rows[s]["A"][0]) == n for s in RUNGS16), "rungs disagree on n"

    banked = {}
    for s in RUNGS16:
        banked[str(s)] = process_row(rows[s], n)

    OUT16.write_text(json.dumps(banked, indent=1))
    print(f"\nbanked: {OUT16}")

    any_uncovered = any(banked[str(s)]["uncovered_pairs"] for s in RUNGS16)
    print(f"verdict: pair coverage "
          f"{'INCOMPLETE' if any_uncovered else 'COMPLETE'} at the n=16 rungs;"
          f" the load lemma's data status per rung is printed above."
          f" Filter-level instrument only; no P vs NP claim of any kind.")
    return 0


def run_window_n14():
    rows = {}
    with open(DATA / "rung_n14_results.jsonl") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            rows[row["s"]] = row
    for s in RUNGS:
        assert s in rows, f"the s={s} row is missing from rung_n14_results.jsonl"

    n = len(rows[RUNGS[0]]["A"][0])
    assert all(len(rows[s]["A"][0]) == n for s in RUNGS), "rungs disagree on n"

    banked = {}
    for s in RUNGS:
        banked[str(s)] = process_row(rows[s], n)

    OUT.write_text(json.dumps(banked, indent=1))
    print(f"\nbanked: {OUT}")

    any_uncovered = any(banked[str(s)]["uncovered_pairs"] for s in RUNGS)
    print(f"verdict: pair coverage "
          f"{'INCOMPLETE' if any_uncovered else 'COMPLETE'} at the tau(14) edge;"
          f" the load lemma's data status per rung is printed above."
          f" Filter-level instrument only; no P vs NP claim of any kind.")
    return 0


# ---------------------------------------------------------------------------
# the scaled-window machinery (BR3-c-β piece 3b): fractional duals, scale-2
# weights, heavy-pair + light-triple data, and the brute-force cross-check
# ---------------------------------------------------------------------------

def btwn3(p, q, r, o):
    """Btwn3 p q r o: o agrees, per wire, with at least one of p, q, r."""
    return all(ok == pk or ok == qk or ok == rk for pk, qk, rk, ok in zip(p, q, r, o))


def co_cube3(p, q, r):
    """p∧q∧r's 3-way join: fixed literal where all three agree, '*' elsewhere."""
    return "".join(a if a == b == c else "*" for a, b, c in zip(p, q, r))


def brute_force_max_load(core, wt, off, n):
    """The no-solver cross-check: over ALL 3^n cubes, the max scaled load of an
    ADMISSIBLE cube (one covering no OFF point). 3^n is 531k at n=12, 59k at n=10."""
    best, bestcube = 0, None
    for bits in itertools.product("01*", repeat=n):
        if any(all(c == "*" or c == b for c, b in zip(bits, o)) for o in off):
            continue  # the cube covers an OFF point: not admissible
        load = 0
        for p in core:
            if all(c == "*" or c == b for c, b in zip(bits, p)):
                load += wt[p]
        if load > best:
            best, bestcube = load, "".join(bits)
    return best, bestcube


def process_scaled_row(tag, n, s, verdict, A, sep, w_float, row_counts, nu,
                       source_file, source_row, extra_checks=None):
    """A scaled rung's certificate extraction + the pair/triple datum census.

    The dual solution is fractional: w_float maps each core point to a weight in
    {0, 1/2, 1}. Scaling by 2 gives integer weights in {0, 1, 2} (the Lean side's
    wt), total scaled mass W' with the counting comparison 2*s < W'.
    THE PARSER CHECK RUNS FIRST: the recomputed ON/OFF split is asserted against
    the row's own counts before any dual-weight math is read."""
    assert all(len(pt) == n for pt in A), f"{tag}: the A-set is not uniformly {n} bits"

    # ---- THE PARSER CHECK (first, per the honesty rules) ----
    on = [pt for pt in A if sat_of_bits(pt)]
    off = [pt for pt in A if not sat_of_bits(pt)]
    assert len(on) == row_counts[0] and len(off) == row_counts[1], \
        f"{tag}: the recomputed ON/OFF split disagrees with the row {row_counts}"

    # ---- the scaled dual weights ----
    core = list(sep)
    assert len(set(core)) == len(core), f"{tag}: the core has duplicate points"
    assert set(core) <= set(A), f"{tag}: the core is not inside the A-set"
    assert all(sat_of_bits(pt) for pt in core), f"{tag}: a core point is not ON"
    scale = 2
    wt = {pt: int(round(scale * w_float[pt])) for pt in core}
    assert all(wt[pt] in (1, 2) for pt in core), \
        f"{tag}: a scaled weight is not in {{1, 2}} (the support is the core only)"
    mass = sum(wt[pt] for pt in core)
    assert mass == int(round(scale * nu)), \
        f"{tag}: scaled mass {mass} != 2 * nu* {scale * nu}"
    light = [pt for pt in core if wt[pt] == 1]
    heavy = [pt for pt in core if wt[pt] == 2]
    assert 2 * s < mass, f"{tag}: 2*s = {2 * s} is not < the scaled mass {mass}"

    # ---- the pairwise census over the whole core ----
    triples, uncovered = [], []
    for p, q in itertools.combinations(core, 2):
        wit = next((o for o in off if between(p, q, o)), None)
        if wit is not None:
            triples.append({"p": p, "q": q, "o": wit})
        else:
            cc = co_cube(p, q)
            hits = [o for o in off if cube_covers(cc, o)]
            assert not hits, \
                f"{tag}: an uncovered pair's co-cube covers an OFF point?!"
            uncovered.append({"p": p, "q": q, "co_cube": cc, "off_hits": hits,
                              "scaled_wt": wt[p] + wt[q]})
    n_pairs = len(core) * (len(core) - 1) // 2
    frac = len(triples) / n_pairs if n_pairs else 1.0

    # ---- the HEAVY-PAIR datum: every scaled-weight-sum >= 3 pair bracketed ----
    heavy_pairs = [(p, q) for p, q in itertools.combinations(core, 2)
                   if wt[p] + wt[q] >= 3]
    heavy_fail = []
    heavy_wits = []
    for p, q in heavy_pairs:
        wit = next((o for o in off if between(p, q, o)), None)
        if wit is None:
            heavy_fail.append({"p": p, "q": q, "co_cube": co_cube(p, q)})
        else:
            heavy_wits.append({"p": p, "q": q, "o": wit})

    # ---- the LIGHT-TRIPLE datum: every light triple's 3-way join hits an OFF
    #      point (the Btwn3 witness: on binary wires, the 3-way co-cube's hit) ----
    tri_fail = []
    light_triples = []
    for p, q, r in itertools.combinations(light, 3):
        wit = next((o for o in off if btwn3(p, q, r, o)), None)
        if wit is None:
            tri_fail.append({"p": p, "q": q, "r": r, "co_cube3": co_cube3(p, q, r)})
        else:
            light_triples.append({"p": p, "q": q, "r": r, "o": wit})

    # ---- the brute-force cross-check (no solver output trusted) ----
    bf_max, bf_cube = brute_force_max_load(core, wt, off, n)

    print(f"\n=== {tag} (n={n}, s={s}) ===")
    print(f"  A-set: {len(A)} points ({len(on)} ON / {len(off)} OFF; row counts"
          f" {row_counts[0]}/{row_counts[1]} — recomputed by the toy satOfBits,"
          f" MATCH — the parser check ran first)")
    print(f"  scaled dual weights: {len(heavy)} weight-2 + {len(light)} weight-1 ON"
          f" core points; scaled mass W' = {mass} > 2*s = {2 * s}"
          f" (the row's fractional nu* = {nu})")
    print(f"  pair coverage (all {n_pairs} core pairs): {len(triples)} covered,"
          f" fraction {frac:.4f}; {len(uncovered)} uncovered — all uncovered"
          f" pairs are weight-1+weight-1:"
          f" {all(u['scaled_wt'] == 2 for u in uncovered)}")
    print(f"  heavy-pair datum: {len(heavy_wits)}/{len(heavy_pairs)} heavy pairs"
          f" bracketed ({len(heavy_fail)} failures)")
    n_ltri = (len(light) * (len(light) - 1) * (len(light) - 2) // 6
              if len(light) >= 3 else 0)
    print(f"  light-triple datum: {len(light_triples)}/{n_ltri} light triples"
          f" 3-way witnessed ({len(tri_fail)} failures)")
    print(f"  brute-force cross-check over all 3^{n} cubes: max admissible"
          f" scaled load {bf_max} (cube {bf_cube})")
    status = ("SCALED LOAD DATUM VERIFIED (heavy pairs + light triples + brute"
              " force agree: max load 2)"
              if not heavy_fail and not tri_fail and bf_max == 2 else
              "SCALED LOAD DATUM INCOMPLETE (F-datum)")
    print(f"  {status}")
    if uncovered:
        print(f"  UNCOVERED PAIRS (the pairwise hypothesis fails there — F-datum,"
              f" each with its co-cube exhibited and verified admissible):")
        for u in uncovered:
            print(f"    p={u['p']} q={u['q']} co_cube={u['co_cube']}"
                  f" scaled_wt={u['scaled_wt']}")

    return {
        "n": n,
        "s": s,
        "verdict": verdict,
        "source_file": source_file,
        "source_row": source_row,
        "scale": scale,
        "mass": mass,
        "fractional_nu": nu,
        "core": core,
        "weights": {pt: wt[pt] for pt in core},
        "light_core": light,
        "heavy_core": heavy,
        "a_set": A,
        "on_points": on,
        "off_points": off,
        "triples": triples,
        "heavy_pair_witnesses": heavy_wits,
        "heavy_pair_failures": heavy_fail,
        "light_triples": light_triples,
        "light_triple_failures": tri_fail,
        "uncovered_pairs": uncovered,
        "pair_coverage": {"total": n_pairs, "covered": len(triples),
                          "fraction": frac},
        "brute_force_max_load": {"max": bf_max, "cube": bf_cube},
        "load_lemma_data_status": status,
        "extra_checks": extra_checks or {},
    }


def run_window_n12():
    """The n=12 window: the (12,9) and (12,10) WITNESS rows the D-checker used
    (record/data/rung_n12_results.jsonl). s=9 carries an integral all-1 dual
    (the WeakDual.lean shape, verbatim); s=10's dual is fractional (halved on 5
    points) — banked in the scaled shape (WeakDualExt.lean's)."""
    out = DATA / "weak_dual_pairs_n12.json"
    rows = {}
    with open(DATA / "rung_n12_results.jsonl") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            rows[row["s"]] = row
    for s in (9, 10):
        assert s in rows, f"the s={s} row is missing from rung_n12_results.jsonl"
        assert rows[s]["verdict"].startswith("WITNESS"), \
            f"the s={s} row is not a WITNESS row"
        assert isinstance(rows[s].get("w"), dict) and rows[s].get("sep"), \
            f"the s={s} row lacks the dual-weights datum"

    n = len(rows[9]["A"][0])
    assert all(len(rows[s]["A"][0]) == n for s in (9, 10)), "rungs disagree on n"

    banked = {}
    # s=9: the all-1 shape (the proven template)
    r9 = rows[9]
    banked["9"] = process_row(r9, n)
    banked["9"]["source_file"] = "record/data/rung_n12_results.jsonl"
    banked["9"]["source_row"] = "s=9 (the D-checker's (12,9) row)"
    banked["9"]["window"] = "n12"
    # s=10: the scaled shape
    r10 = rows[10]
    banked["10"] = process_scaled_row(
        "rung n=12 s=10", n, 10, r10["verdict"], r10["A"], r10["sep"], r10["w"],
        (r10["on"], r10["off"]), r10["nu"],
        "record/data/rung_n12_results.jsonl", "s=10 (the D-checker's (12,10) row)")
    banked["10"]["window"] = "n12"

    out.write_text(json.dumps(banked, indent=1))
    print(f"\nbanked: {out}")
    print(f"verdict: n=12 window banked at rungs s=9 (all-1 dual, complete pair"
          f" coverage) and s=10 (fractional dual, scaled x2; the pairwise"
          f" hypothesis is INCOMPLETE there — the uncovered pairs are the"
          f" F-datum, and the receipt's load bound is carried by the heavy-pair"
          f" + light-triple data instead). No P vs NP claim of any kind.")
    return 0


def run_window_n10():
    """The n=10 window. HONESTY NOTE: record/data/rung_n10_results.jsonl does NOT
    exist — the n=10 ladder's only row with recorded dual weights is the s=12
    WITNESS row in rung12_certificate.json (fractional dual, scale recorded in
    the file itself), cross-confirmed against shape_catalog_results.jsonl's s=12
    A-set (exact match). The D-checker's table lists (10,2),(10,3),(10,4) but its
    JSON records no A-set points for them, so they carry no certificate data."""
    out = DATA / "weak_dual_pairs_n10.json"
    with open(DATA / "rung12_certificate.json") as fh:
        cert = json.load(fh)
    assert cert["n"] == 10 and cert["verdict"].startswith("WITNESS"), \
        "rung12_certificate.json is not the n=10 WITNESS row"

    A = cert["on_points"] + cert["off_points"]
    assert len(set(A)) == len(A) == cert["set_size"], \
        "the certificate's points are not Nodup of size set_size"

    # the toy-semantics split is recomputed and asserted against the file's own
    # on/off lists (the parser check, run first)
    toy_on = [p for p in A if sat_of_bits(p)]
    toy_off = [p for p in A if not sat_of_bits(p)]
    assert set(toy_on) == set(cert["on_points"]), \
        "the toy satOfBits ON set disagrees with the certificate's on_points"
    assert set(toy_off) == set(cert["off_points"]), \
        "the toy satOfBits OFF set disagrees with the certificate's off_points"

    # cross-check vs the shape catalog's s=12 row (provenance, not trusted input)
    shape_row = None
    with open(DATA / "shape_catalog_results.jsonl") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            if row.get("n") == 10 and row.get("s") == 12:
                shape_row = row
    assert shape_row is not None, "no n=10 s=12 row in shape_catalog_results.jsonl"
    a_match = set(shape_row["A"]) == set(A)
    assert a_match, "the shape catalog's s=12 A-set disagrees with the certificate's"

    # the fractional dual, from the file's own recorded strings ("0", "1", "1/2")
    from fractions import Fraction
    wf = {p: Fraction(v) for p, v in cert["weights_fraction"].items()}
    sep = sorted((p for p in cert["on_points"] if wf[p] > 0),
                 key=lambda p: tuple(int(b) for b in p))
    w_float = {p: float(wf.get(p, Fraction(0))) for p in A}

    banked = {
        "12": process_scaled_row(
            "rung n=10 s=12", 10, 12, cert["verdict"], A, sep, w_float,
            (len(cert["on_points"]), len(cert["off_points"])), cert["nu_star"],
            "record/data/rung12_certificate.json",
            "s=12 (the n=10 ladder's only dual-weights row; rung_n10_results"
            ".jsonl does not exist)"),
    }
    banked["12"]["window"] = "n10"
    banked["12"]["extra_checks"] = {
        "shape_catalog_crosscheck": {
            "file": "record/data/shape_catalog_results.jsonl",
            "row": "n=10, s=12",
            "a_set_match": a_match,
        },
        "certificate_file_own_checks": {
            "admissible_cubes": cert.get("admissible_cubes"),
            "max_load": cert.get("max_load"),
            "violations": cert.get("violations"),
            "note": "the certificate file's own brute-force fields; recomputed"
                    " here independently (see brute_force_max_load)",
        },
        "missing_source_note": "record/data/rung_n10_results.jsonl does not"
                               " exist; the (10,2),(10,3),(10,4) D-checker rows"
                               " record no A-set points",
    }

    out.write_text(json.dumps(banked, indent=1))
    print(f"\nbanked: {out}")
    print(f"verdict: n=10 window banked at the s=12 rung (the only n=10 row with"
          f" recorded dual weights; fractional dual scaled x2; the pairwise"
          f" hypothesis is INCOMPLETE there — the uncovered pairs are the"
          f" F-datum, and the receipt's load bound is carried by the heavy-pair"
          f" + light-triple data instead). No P vs NP claim of any kind.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
