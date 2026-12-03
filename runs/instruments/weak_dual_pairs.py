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

    print(f"\n=== rung n=14, s={s} ===")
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
    elif window == "all":
        run_window_n12()
        run_window_n10()
    else:
        print(f"unknown window {window!r}; expected n14 | n12 | n10 | all")
        return 2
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


if __name__ == "__main__":
    sys.exit(main())
