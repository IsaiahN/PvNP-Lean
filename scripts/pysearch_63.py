# -*- coding: utf-8 -*-
"""
PYTHON COMBINATORIAL PROGRAM SYNTHESIS ROOM 63 (records-only; A-side answer-function synthesis).

SINGLE QUESTION (unbundled, precisely typed as a programming problem):
    synthesize a Python-computable FUNCTION H(M) -- where M is the source/code of
    a candidate polynomial-time algorithm claiming to compute #SAT on 3-CNF
    formulas -- that outputs a 3-CNF formula phi = H(M) on which
    M(phi) != #SAT(phi).  Witness-function shape of forall M exists phi
    (#3SAT notin FP, equivalently #P not subset FP).

HONEST FRAME (METHODOLOGY ADDENDUM 5):
    This driver is a CENSUS-COMPLETION + FALSIFICATION tool.  Finding a correct H
    on ALL polynomial-time M is the lower-bound statement itself and cannot be
    established by finite search; failing to find one carries NO information
    about #P not subset FP.  A surviving generator is only "candidate generator
    SURVIVING the tested M-population", never "verified".  A negative result is
    scoped to "no generator of cost <= c in DSL X kills any M in the tested
    population".

FIXED BUDGET -- DECLARED BEFORE THE FIRST RUN, HONORED WITHOUT WIDENING [A]:
    exact tolerance          : 0 (binary exactness only; no post-hoc widening)
    max_n_exhaustive         : 4 variables, non-tautological distinct-variable
                               3-clauses; n=3 all 2^8=256 formulas, n=4 all
                               formulas with <= 6 clauses (1,148,017 formulas)
    stratified bank          : n <= 8 variables, <= 24 clauses, 6 named families
    M_population_cap         : 48 (compositional poly-time counter DSL, cost <= 3)
    generator_max_cost       : 3 (formula-construction DSL, 8 primitive families)
    generator_candidate_cap  : 1200 ASTs generated bottom-up
    probe_set_size           : 12 (formulas H may query M on)
    wall_time_cap_s          : 240.0 (multiprocessing over independent generators)
    train fraction           : 0.6, family-stratified deterministic split
    refusal                  : any formula exceeding n<=8 / 24 clauses or any
                               unrealizable diagonal target is BOOKED AS REFUSAL;
                               never repaired by widening tolerance or caps.

NO .lean EDITS.  NO existing paper or script modified.  NO P=NP / P!=NP claim.
NO sorry / axiom / smuggling.  Results: pysearch_63_results.json.
"""
import array
import hashlib
import itertools
import json
import multiprocessing as mp
import os
import pickle
import random
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TMP = r"C:\Users\Admin\AppData\Local\Temp\opencode"
OUT_JSON = os.path.join(HERE, "pysearch_63_results.json")
STATE_PKL = os.path.join(TMP, "pysearch_63_state.pkl")

# ==========================================================================
# THE FROZEN BUDGET (single source of truth)
# ==========================================================================
BUDGET = dict(
    exact_tolerance=0,
    max_n_exhaustive=4,
    max_clauses_exhaustive={3: 8, 4: 6},
    max_n_constructed=8,
    max_clauses_constructed=24,
    M_population_cap=48,
    M_dsl_max_cost=3,
    M_candidate_cap=3000,
    M_probe_for_equivalence=32,
    generator_max_cost=3,
    generator_candidate_cap=1200,
    probe_set_size=12,
    wall_time_cap_s=240.0,
    train_fraction=0.6,
    workers=min(4, os.cpu_count() or 1),
    seed=63,
)

# ==========================================================================
# SECTION 1 -- EXACT BITMASK GROUND ENGINE
# ==========================================================================
_POOL_CACHE = {}
_EXCL_CACHE = {}
_FULL_CACHE = {}


def full_mask(n):
    if n not in _FULL_CACHE:
        _FULL_CACHE[n] = (1 << (1 << n)) - 1
    return _FULL_CACHE[n]


def clause_pool(n):
    """All non-tautological 3-clauses with 3 distinct variables over n vars,
    in lexicographic canonical order: clause = ((v1,s1),(v2,s2),(v3,s3)),
    s=0 means positive literal x_v, s=1 means negated literal ~x_v."""
    if n not in _POOL_CACHE:
        pool = []
        for vs in itertools.combinations(range(n), 3):
            for signs in itertools.product((0, 1), repeat=3):
                pool.append(tuple(zip(vs, signs)))
        _POOL_CACHE[n] = tuple(pool)
    return _POOL_CACHE[n]


def excl_masks(n):
    """Bitmask over 2^n assignments falsifying each clause in clause_pool(n)."""
    if n not in _EXCL_CACHE:
        full = full_mask(n)
        arr = []
        for cl in clause_pool(n):
            base = 0
            used = 0
            for v, s in cl:
                if s:
                    base |= 1 << v
                used |= 1 << v
            free = ((1 << n) - 1) & ~used   # free VARIABLE bits, n bits
            em = 0
            sub = free
            while True:
                em |= 1 << (base | sub)      # assignment index in 0..2^n-1
                if sub == 0:
                    break
                sub = (sub - 1) & free
            arr.append(em)
        _EXCL_CACHE[n] = tuple(arr)
    return _EXCL_CACHE[n]


def exact_sat(n, cl_idx):
    """Exact #SAT of the 3-CNF given by clause-pool indices cl_idx."""
    em = excl_masks(n)
    e = 0
    for c in cl_idx:
        e |= em[c]
    return (full_mask(n) & ~e).bit_count()


def build_exhaustive_ground():
    """Cache exact #SAT ground once: all formulas up to n=4 within clause cap.
    Compact arrays: keys = pool-bitmask (uint32), counts (uint8), m (uint8)."""
    t0 = time.time()
    ground = {}
    for n in (3, 4):
        cap = BUDGET["max_clauses_exhaustive"][n]
        pool_size = len(clause_pool(n))
        em = excl_masks(n)
        full = full_mask(n)
        keys = array.array("I")
        counts = array.array("B")
        ms = array.array("B")
        hist = {}
        count_index = {}
        for m in range(0, cap + 1):
            for comb in itertools.combinations(range(pool_size), m):
                e = 0
                key = 0
                for c in comb:
                    e |= em[c]
                    key |= 1 << c
                cnt = (full & ~e).bit_count()
                keys.append(key)
                counts.append(cnt)
                ms.append(m)
                hist[cnt] = hist.get(cnt, 0) + 1
                if cnt not in count_index:
                    count_index[cnt] = (n, comb)
        ground[n] = dict(keys=keys, counts=counts, ms=ms,
                         n_formulas=len(keys), hist=dict(sorted(hist.items())),
                         count_index=count_index, pool_size=pool_size)
    return ground, time.time() - t0


def key_to_clidx(key, n):
    out = []
    c = 0
    while key:
        if key & 1:
            out.append(c)
        key >>= 1
        c += 1
    return tuple(out)


# ==========================================================================
# SECTION 2 -- STRATIFIED FORMULA BANK (METHODOLOGY ADDENDUM 1)
# ==========================================================================
def norm_formula(n, cl_idx):
    return (n, tuple(sorted(set(cl_idx))))


def rng_for(tag):
    h = hashlib.sha256(("room63|" + tag).encode()).digest()
    return random.Random(int.from_bytes(h[:8], "big"))


def find_formula_with_count(n, m_cap, target, seed_tag):
    """Deterministic search for a 3-CNF on n vars, <= m_cap clauses, with
    exact count = target; uses the cached exhaustive ground if available."""
    r = rng_for("find|%s|%d|%d|%d" % (seed_tag, n, m_cap, target))
    pool = len(clause_pool(n))
    for _ in range(30000):
        m = r.randint(0, m_cap)
        comb = tuple(sorted(r.sample(range(pool), m)))
        if exact_sat(n, comb) == target:
            return norm_formula(n, comb)
    return None


def gen_random_threshold(n, tag):
    r = rng_for(tag)
    m = int(round(4.267 * n))
    pool = len(clause_pool(n))
    return norm_formula(n, r.sample(range(pool), min(m, pool)))


def gen_tribes_like(nblocks, tag):
    """TRIBES-like: disjoint blocks of 3 variables, each block = strict-majority
    'half' gadget (4 clauses over 3 vars -> 4 of 8 assignments).  Total n=3*nblocks,
    exact count = 4^nblocks."""
    cl = []
    for b in range(nblocks):
        base = 3 * b
        # forbid assignments with <= 1 true in this block (4 clauses)
        for keep in range(3):
            cs = []
            for v in range(3):
                cs.append((base + v, 0 if v != keep else 1))
            cl.append(cs)
        cl.append([(base + v, 0) for v in range(3)])
    pool = clause_pool(3 * nblocks)
    idx = {c: i for i, c in enumerate(pool)}
    return norm_formula(3 * nblocks, [idx[tuple(c)] for c in cl])


def gen_planted(n, tag):
    r = rng_for(tag)
    planted = r.randrange(1 << n)
    m = int(round(4.267 * n))
    em = excl_masks(n)
    good = [c for c, e in enumerate(em) if not ((e >> planted) & 1)]
    return norm_formula(n, r.sample(good, min(m, len(good))))


def gen_read_twice(n, tag):
    """Greedy construction with each variable occurring in <= 2 clauses."""
    r = rng_for(tag)
    pool = list(enumerate(clause_pool(n)))
    r.shuffle(pool)
    deg = [0] * n
    chosen = []
    for c, cl in pool:
        if all(deg[v] < 2 for v, _ in cl):
            chosen.append(c)
            for v, _ in cl:
                deg[v] += 1
            if len(chosen) >= 2 * n // 3:
                break
    return norm_formula(n, chosen)


def build_bank_with_ground(ground):
    bank = []
    fam_index = {}

    def add(family, n, cl_idx, note=""):
        f = norm_formula(n, cl_idx)
        cnt = exact_sat(n, f[1])
        rec = dict(fid=len(bank), family=family, n=n, m=len(f[1]),
                   clauses=list(f[1]), exact=cnt, note=note)
        bank.append(rec)
        fam_index.setdefault(family, []).append(rec["fid"])

    r = rng_for("bank|exhaustive")
    for n in (3, 4):
        G = ground[n]
        total = G["n_formulas"]
        picks = sorted(set([0, total // 4, total // 2, 3 * total // 4, total - 1]
                           + r.sample(range(total), 14 if n == 3 else 22)))
        for p in picks:
            add("exhaustive_small", n, key_to_clidx(G["keys"][p], n),
                "ground_idx=%d" % p)

    # F1: random near satisfiability threshold
    for n in (5, 6, 7):
        for k in range(5):
            f = gen_random_threshold(n, "thr|%d|%d" % (n, k))
            add("random_threshold", f[0], f[1], "m=round(4.267n)")

    # F2: TRIBES-like
    for nb in (1, 2):
        f = gen_tribes_like(nb, "tribes|%d" % nb)
        add("tribes_like", f[0], f[1], "nblocks=%d" % nb)

    # F3: planted-solution
    for n in (5, 6, 7):
        for k in range(5):
            f = gen_planted(n, "plant|%d|%d" % (n, k))
            add("planted_solution", f[0], f[1], "planted")

    # F4: read-twice
    for n in (6, 8):
        for k in range(5):
            f = gen_read_twice(n, "rt|%d|%d" % (n, k))
            add("read_twice", f[0], f[1], "deg<=2")

    # F5: strict-majority half/plus/minus (exact counts 2^(n-1)-1, 2^(n-1), 2^(n-1)+1 at n=4)
    for name, target in (("minus", 7), ("half", 8), ("plus", 9)):
        f = find_formula_with_count(4, 6, target, "hpm|" + name)
        assert f is not None, ("half/plus/minus unrealizable", name)
        add("strict_majority_hpm", f[0], f[1], name)
    for name, target in (("minus", 15), ("half", 16), ("plus", 17)):
        f = find_formula_with_count(5, 8, target, "hpm|" + name + "|n5")
        if f is not None:
            add("strict_majority_hpm", f[0], f[1], name + "_n5")

    # probe set: 12 formulas spanning all families (declared before M generation)
    probe_ids = []
    fams = ["exhaustive_small", "random_threshold", "tribes_like",
            "planted_solution", "read_twice", "strict_majority_hpm"]
    for fam in fams:
        ids = fam_index[fam]
        probe_ids.extend(ids[:2] if fam != "exhaustive_small" else [ids[0], ids[-1]])
    probe_ids = probe_ids[:BUDGET["probe_set_size"]]
    return bank, fam_index, probe_ids


# ==========================================================================
# SECTION 3 -- COMPOSITIONAL POLYNOMIAL-TIME COUNTER DSL FOR M
# ==========================================================================
FEATURES = (
    "two_pow_n", "m", "lits", "vars", "max_cover", "ie1", "ie2",
    "indep", "exact_small", "comp_decomp", "dpll_cap", "lookup_nm",
    "hash_mod",
)
FEAT_ID = {f: i for i, f in enumerate(FEATURES)}
FEAT_FAMILY = {
    "two_pow_n": "syntax", "m": "syntax", "lits": "syntax", "vars": "syntax",
    "max_cover": "union_bound", "ie1": "incl_excl1", "ie2": "incl_excl2",
    "indep": "indep_product", "exact_small": "trunc_table",
    "comp_decomp": "component_split", "dpll_cap": "dpll_branch",
    "lookup_nm": "small_lookup", "hash_mod": "hash_table",
}
OPS = ("ADD", "SUB", "MUL", "MAX", "MIN", "CLAMP", "HALF")
OP_ID = {o: i for i, o in enumerate(OPS)}


_VARBIT_CACHE = {}


def var_bit_masks(n):
    """var_bit_masks[n][v][b] = bitmask over assignment indices with x_v = b."""
    if n not in _VARBIT_CACHE:
        out = []
        for v in range(n):
            m0 = 0
            for a in range(1 << n):
                if not ((a >> v) & 1):
                    m0 |= 1 << a
            out.append((m0, full_mask(n) & ~m0))
        _VARBIT_CACHE[n] = tuple(out)
    return _VARBIT_CACHE[n]


def dpll_cap_count(n, cl_idx, node_cap=64):
    """Exact DPLL branching count with declared node cap; if cap is exhausted
    the accumulated partial count is returned (polynomial-time truncation)."""
    em = excl_masks(n)
    excl = [em[c] for c in cl_idx]
    full = full_mask(n)
    vb = var_bit_masks(n)
    nodes = [0]
    complete = [True]

    def rec(avail, assigned_mask):
        nodes[0] += 1
        if nodes[0] > node_cap:
            complete[0] = False
            return 0
        if not avail:
            return assigned_mask.bit_count()
        v = min(v for v, _ in clause_pool(n)[cl_idx[avail[0]]])
        tot = 0
        for bit in (0, 1):
            am = vb[v][bit]
            nxt = [ci for ci in avail if excl[ci] & am]
            tot += rec(tuple(nxt), assigned_mask & am)
            if not complete[0]:
                return tot
        return tot

    return rec(tuple(range(len(excl))), full)


def comp_decomp_count(n, cl_idx):
    """Exact #SAT by connected-component factorization over shared variables."""
    pool = clause_pool(n)
    var_clauses = {v: [] for v in range(n)}
    for ci in cl_idx:
        for v, _ in pool[ci]:
            var_clauses[v].append(ci)
    seen = set()
    prod = 1 << (n - sum(1 for v in range(n) if var_clauses[v]))  # free variables
    for v in range(n):
        if v in seen or not var_clauses[v]:
            continue
        stack = [v]
        seen.add(v)
        comp_vars = set()
        comp_cl = set()
        while stack:
            u = stack.pop()
            comp_vars.add(u)
            for ci in var_clauses[u]:
                comp_cl.add(ci)
                for w, _ in pool[ci]:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
        vs = sorted(comp_vars)
        if len(vs) > 8:
            return -1  # refused by declared component cap
        remap = {old: i for i, old in enumerate(vs)}
        cn = len(vs)
        em = excl_masks(cn)
        subpool = clause_pool(cn)
        e = 0
        for ci in comp_cl:
            mapped = tuple(sorted((remap[v], s) for v, s in pool[ci]))
            e |= em[subpool.index(mapped)]
        prod *= ((full_mask(cn) & ~e).bit_count())
    return prod


def feature_vector(n, cl_idx, exact, lookup_table):
    m = len(cl_idx)
    em = excl_masks(n)
    two_n = 1 << n
    ex = [em[c] for c in cl_idx]
    sum_single = sum(x.bit_count() for x in ex)
    ie1 = two_n - sum_single
    s2 = 0
    for i in range(m):
        for j in range(i + 1, m):
            s2 += (ex[i] & ex[j]).bit_count()
    ie2 = ie1 + s2
    var_mask = 0
    for c in cl_idx:
        for v, _ in clause_pool(n)[c]:
            var_mask |= 1 << v
    indep = int(round((0.875 ** m) * two_n))
    exact_small = exact if n <= BUDGET["max_n_exhaustive"] else ie1
    comp = comp_decomp_count(n, cl_idx)
    dpll = dpll_cap_count(n, cl_idx)
    lk = lookup_table.get((n, m), indep)
    hv = int(hashlib.sha256((",".join(map(str, cl_idx)) + "|%d" % n).encode()).hexdigest()[:8], 16)
    return (
        two_n, m, 3 * m, var_mask.bit_count(), two_n - (ex[0].bit_count() if m else 0),
        ie1, ie2, indep, exact_small, comp, dpll, lk, hv % (two_n + 1),
    )


def build_lookup_table(ground):
    """Small lookup/table program: mean exact count by (n,m) bucket on n<=4 ground."""
    tbl = {}
    for n in (3, 4):
        G = ground[n]
        sums = {}
        for i in range(G["n_formulas"]):
            key = (n, G["ms"][i])
            sums[key] = sums.get(key, 0) + G["counts"][i]
        # bucket counts from binomials
        for (nn, mm), s in sums.items():
            from math import comb
            tbl[(nn, mm)] = int(round(s / comb(G["pool_size"], mm)))
    return tbl


def m_ast_bits(ast):
    if ast[0] == "leaf":
        return 4
    return 3 + m_ast_bits(ast[2]) + (m_ast_bits(ast[3]) if len(ast) == 4 else 0)


def m_ast_str(ast):
    if ast[0] == "leaf":
        return ast[1]
    if ast[1] == "HALF":
        return "HALF(%s)" % m_ast_str(ast[2])
    return "%s(%s,%s)" % (ast[1], m_ast_str(ast[2]), m_ast_str(ast[3]))


def m_cost(ast):
    if ast[0] == "leaf":
        return 1
    return 1 + m_cost(ast[2]) + (m_cost(ast[3]) if len(ast) == 4 else 0)


def compile_m(ast):
    """Compile M AST to a fast evaluator over feature tuples."""
    if ast[0] == "leaf":
        idx = FEAT_ID[ast[1]]
        return lambda fv: fv[idx]
    op = ast[1]
    g1 = compile_m(ast[2])
    if op == "HALF":
        return lambda fv: g1(fv) // 2
    g2 = compile_m(ast[3])
    if op == "ADD":
        return lambda fv: g1(fv) + g2(fv)
    if op == "SUB":
        return lambda fv: g1(fv) - g2(fv)
    if op == "MUL":
        return lambda fv: g1(fv) * g2(fv)
    if op == "MAX":
        return lambda fv: max(g1(fv), g2(fv))
    if op == "MIN":
        return lambda fv: min(g1(fv), g2(fv))
    if op == "CLAMP":
        return lambda fv: max(0, min(g1(fv), fv[0]))
    raise ValueError(op)


def enumerate_m_population(eval_fv):
    """Bottom-up enumerative synthesis of candidate counting programs M over
    the polynomial-time DSL, dedup by observational-equivalence vector on a
    fixed probe set; ONE representative per class (shortest desc bits)."""
    max_cost = BUDGET["M_dsl_max_cost"]
    cap = BUDGET["M_candidate_cap"]
    by_cost = {1: [("leaf", f) for f in FEATURES]}
    used = len(by_cost[1])
    for c in range(2, max_cost + 1):
        out = [("op", "HALF", a) for a in by_cost.get(c - 1, [])]
        for c1 in range(1, c):
            c2 = c - 1 - c1
            if c2 < 1:
                continue
            for a in by_cost.get(c1, []):
                for b in by_cost.get(c2, []):
                    for op in OPS:
                        if op == "HALF":
                            continue
                        out.append(("op", op, a, b))
        remaining = max(0, cap - used)
        if len(out) > remaining:
            # deterministic stride spread across the full cost-c enumeration
            step = max(1, len(out) // remaining) if remaining else 1
            out = out[::step][:remaining]
        used += len(out)
        by_cost[c] = out
        if used >= cap:
            break

    all_asts = [a for c in sorted(by_cost) for a in by_cost[c]][:cap]
    classes = {}
    for ast in all_asts:
        s = m_ast_str(ast)
        bits = m_ast_bits(ast)
        fn = compile_m(ast)
        vec = tuple(fn(eval_fv[i]) for i in range(BUDGET["M_probe_for_equivalence"]))
        prev = classes.get(vec)
        if prev is None:
            classes[vec] = dict(ast=ast, source=s, bits=bits, cost=m_cost(ast),
                                primary_family=FEAT_FAMILY[ast[1] if ast[0] == "leaf" else
                                                          _first_leaf(ast)[1]],
                                class_size=1)
        else:
            prev["class_size"] += 1
            if (bits, s) < (prev["bits"], prev["source"]):
                # replace representative, keep class size
                prev.update(ast=ast, source=s, bits=bits, cost=m_cost(ast),
                            primary_family=FEAT_FAMILY[ast[1] if ast[0] == "leaf" else
                                                      _first_leaf(ast)[1]])
    reps = sorted(classes.values(), key=lambda r: (r["bits"], r["source"]))
    return reps, dict(total_asts=len(all_asts), n_equivalence_classes=len(reps),
                      by_cost={str(c): len(by_cost[c]) for c in by_cost})


def _first_leaf(ast):
    while ast[0] != "leaf":
        ast = ast[2]
    return ast


def select_m_population(reps):
    """Family-stratified deterministic selection of <= M_population_cap M's,
    and family-stratified train/held-out split (whole primary families held out)."""
    groups = {}
    for r in reps:
        groups.setdefault(r["primary_family"], []).append(r)
    # deterministic family order by hash of family name
    fam_order = sorted(groups, key=lambda f: hashlib.sha256(("fam|" + f).encode()).hexdigest())
    cap = BUDGET["M_population_cap"]
    selected = []
    idx = 0
    while len(selected) < cap:
        added = False
        for fam in fam_order:
            if idx < len(groups[fam]) and len(selected) < cap:
                selected.append(groups[fam][idx])
                added = True
        if not added:
            break
        idx += 1
    # family-stratified split: whole primary families are assigned to train or
    # held-out by a deterministic family hash (never by individual M behavior).
    ho_fams = set()
    for fam in fam_order:
        hv = int(hashlib.sha256(("split|" + fam).encode()).hexdigest()[:8], 16)
        if (hv % 100) < 100 * (1 - BUDGET["train_fraction"]):
            ho_fams.add(fam)
    if not ho_fams:
        ho_fams.add(fam_order[-1])
    for i, r in enumerate(selected):
        r["mid"] = i
        r["source"] = "M%d: %s" % (i, r["source"])
        r["split"] = "heldout" if r["primary_family"] in ho_fams else "train"
    return selected, fam_order


# ==========================================================================
# SECTION 4 -- GENERATOR DSL FOR H (BOTTOM-UP ENUMERATIVE SYNTHESIS)
# ==========================================================================
FAMILY_IDS = ("exhaustive_small", "random_threshold", "tribes_like",
              "planted_solution", "read_twice", "strict_majority_hpm")


def generator_desc_bits(ast):
    tag, = (ast[0],)
    tag_bits = 4
    arg_bits = 3
    if tag == "seed":
        return tag_bits + arg_bits
    if tag == "probe":
        return tag_bits + arg_bits
    if tag == "diag":
        return tag_bits + arg_bits + 1
    if tag == "card_marker":
        return tag_bits + arg_bits
    if tag in ("clsel", "neg", "hashlift"):
        return tag_bits + arg_bits + generator_desc_bits(ast[1])
    if tag == "pad":
        return tag_bits + 2 + generator_desc_bits(ast[1])
    if tag == "cardgate":
        return tag_bits + 3 + generator_desc_bits(ast[1])
    if tag == "selfprod":
        return tag_bits + generator_desc_bits(ast[1])
    if tag == "union":
        return tag_bits + generator_desc_bits(ast[1]) + generator_desc_bits(ast[2])
    raise ValueError(tag)


def generator_ast_str(ast):
    t = ast[0]
    if t == "seed":
        return "SEED(%s)" % ast[1]
    if t == "probe":
        return "PROBE(%d)" % ast[1]
    if t == "diag":
        return "DIAG(%d,%+d)" % (ast[1], ast[2])
    if t == "card_marker":
        return "CARDMARK(%d)" % ast[1]
    if t in ("clsel", "neg", "hashlift", "pad", "cardgate", "selfprod"):
        return "%s(%s,%s)" % (t.upper(), generator_ast_str(ast[1]), ",".join(map(str, ast[2:])))
    if t == "union":
        return "UNION(%s,%s)" % (generator_ast_str(ast[1]), generator_ast_str(ast[2]))
    raise ValueError(t)


def generator_cost(ast):
    if ast[0] in ("seed", "probe"):
        return 1
    if ast[0] in ("diag", "card_marker"):
        return 2
    if ast[0] == "union":
        return 1 + generator_cost(ast[1]) + generator_cost(ast[2])
    return 1 + generator_cost(ast[1])


def _idx_map(n):
    return {c: i for i, c in enumerate(clause_pool(n))}


def shift_clauses(n_a, cl_a, n_b, cl_b):
    """Variable-disjoint union: shift b's variable indices by n_a."""
    pool_b = clause_pool(n_b)
    pool_ab = _idx_map(n_a + n_b)
    out = list(cl_a)
    for ci in cl_b:
        cl = pool_b[ci]
        mapped = tuple(sorted((v + n_a, s) for v, s in cl))
        out.append(pool_ab[mapped])
    return norm_formula(n_a + n_b, out)


def force_zero_gadget():
    """3 fresh vars u,v,w forced to 0 by 4 clauses; count-preserving pad."""
    pool = _idx_map(3)
    cs = []
    for s1 in (0, 1):
        for s2 in (0, 1):
            cs.append(pool[((0, 0), (1, s1), (2, s2))])
    return norm_formula(3, cs)


def marker_gadget(t):
    """3 fresh vars with exactly t models (t in 0..8), from n=3 exhaustive ground."""
    G = _STATE["ground"][3]
    target = max(0, min(8, t))
    return norm_formula(3, G["count_index"][target][1])


def apply_generator(ast, m_answer, state):
    """Evaluate H(M) = phi for one generator AST and one M's probe answer vector.
    Returns (formula_or_None, refusal_reason_or_None)."""
    bank = state["bank"]
    fam_rep = state["fam_rep"]
    probe_ids = state["probe_ids"]
    ground4 = state["ground"][4]
    n4_cap = BUDGET["max_clauses_exhaustive"][4]

    def rec(a):
        t = a[0]
        if t == "seed":
            fid = fam_rep[a[1]]
            f = bank[fid]
            return (f["n"], tuple(f["clauses"]))
        if t == "probe":
            f = bank[probe_ids[a[1]]]
            return (f["n"], tuple(f["clauses"]))
        if t == "diag":
            target = m_answer[a[1]] + a[2]
            # CountDelayedDiagonal-style construction: find a 3-CNF with exactly
            # `target` models inside the DECLARED n=4, <=6-clause ground model.
            if target < 0 or target > 16 or target not in ground4["count_index"]:
                return None
            n_t, comb = ground4["count_index"][target]
            if n_t != 4 or len(comb) > n4_cap:
                return None
            return (n_t, tuple(comb))
        if t == "card_marker":
            return marker_gadget(a[1])
        if t == "clsel":
            child = rec(a[1])
            if child is None:
                return None
            n, cl = child
            mod = a[2]
            return norm_formula(n, [c for i, c in enumerate(cl) if i % mod == 0])
        if t == "neg":
            child = rec(a[1])
            if child is None:
                return None
            n, cl = child
            pool = clause_pool(n)
            r = a[2] % max(1, len(cl))
            idx = cl[r]
            newcl = [(v, 1 - s) if v == a[3] % n else (v, s) for v, s in pool[idx]]
            cl2 = list(cl)
            cl2[r] = _idx_map(n)[tuple(sorted(newcl))]
            return norm_formula(n, cl2)
        if t == "hashlift":
            child = rec(a[1])
            if child is None:
                return None
            n, cl = child
            r = rng_for("hashlift|%d|%d" % (a[2], n))
            perm = list(range(n))
            r.shuffle(perm)
            pool = clause_pool(n)
            idx = _idx_map(n)
            out = [idx[tuple(sorted((perm[v], s) for v, s in pool[c]))] for c in cl]
            return norm_formula(n, out)
        if t == "pad":
            child = rec(a[1])
            if child is None:
                return None
            n, cl = child
            k = a[2]
            mode = a[3]
            if n + k > BUDGET["max_n_constructed"]:
                return None
            if mode == "free":
                return (n + k, cl)
            # zero pad: conjoin force_zero_gadget() k/3 times
            g = force_zero_gadget()
            cur = (n, cl)
            for _ in range(k // 3):
                cur = shift_clauses(cur[0], cur[1], g[0], g[1])
            return cur
        if t == "selfprod":
            child = rec(a[1])
            if child is None:
                return None
            return shift_clauses(child[0], child[1], child[0], child[1])
        if t == "union":
            c1, c2 = rec(a[1]), rec(a[2])
            if c1 is None or c2 is None:
                return None
            return shift_clauses(c1[0], c1[1], c2[0], c2[1])
        if t == "cardgate":
            child = rec(a[1])
            if child is None:
                return None
            mk = marker_gadget(a[2])
            return shift_clauses(child[0], child[1], mk[0], mk[1])
        raise ValueError(t)

    try:
        f = rec(ast)
        if f is None:
            return None, "unrealizable_target_or_child"
        n, cl = f
        if n > BUDGET["max_n_constructed"] or len(cl) > BUDGET["max_clauses_constructed"]:
            return None, "formula_cap"
        return f, None
    except (IndexError, ValueError, KeyError):
        return None, "construction_error"


def enumerate_generator_asts():
    """Bottom-up enumerative synthesis of generator ASTs by increasing cost."""
    P = BUDGET["probe_set_size"]
    cost1 = ([("seed", f) for f in FAMILY_IDS]
             + [("probe", i) for i in range(P)])
    cost2 = ([("diag", i, d) for i in range(P) for d in (-1, 1)]
             + [("card_marker", t) for t in (0, 1, 2, 4, 7, 8)])
    by_cost = {1: cost1, 2: cost2}
    cap = BUDGET["generator_candidate_cap"]
    max_cost = BUDGET["generator_max_cost"]
    for c in range(3, max_cost + 1):
        out = []
        for base in by_cost.get(c - 1, []):
            for mod in (2, 3):
                out.append(("clsel", base, mod))
            out.append(("neg", base, 0, 0))
            out.append(("hashlift", base, c))
            out.append(("selfprod", base))
            out.append(("pad", base, 3, "zero"))
            out.append(("pad", base, 1, "free"))
            out.append(("cardgate", base, 4))
        # binary unions: (1, c-2) only, to bound branching
        for a in by_cost.get(1, []):
            for b in by_cost.get(c - 2, []):
                out.append(("union", a, b))
                out.append(("union", b, a))
        by_cost[c] = out[:max(0, cap - sum(len(by_cost[k]) for k in range(1, c)))]
        if sum(len(by_cost[k]) for k in range(1, c + 1)) >= cap:
            break
    all_asts = [a for c in sorted(by_cost) for a in by_cost[c]][:cap]
    return all_asts, {str(c): len(by_cost[c]) for c in by_cost}


# ==========================================================================
# SECTION 5 -- WORKER STATE / PARALLEL EVALUATION
# ==========================================================================
_STATE = {}


def init_worker(state_path):
    global _STATE
    with open(state_path, "rb") as fh:
        _STATE = pickle.load(fh)
    # compile M evaluators in the worker (closures are not picklable)
    for M in _STATE["ms"]:
        M["fn"] = compile_m(M["ast"])
    _STATE["train_pos"] = {mid: i for i, mid in enumerate(sorted(_STATE["train_ids"]))}
    _STATE["heldout_pos"] = {mid: i for i, mid in enumerate(sorted(_STATE["heldout_ids"]))}


def get_fv_exact(st, key):
    """Exact #SAT + feature vector for any constructed formula, cached per worker."""
    fv_map = st["fv_by_formula"]
    ex_map = st["exact_by_formula"]
    if key not in fv_map:
        n, cl = key
        ex = exact_sat(n, cl)
        fv_map[key] = feature_vector(n, cl, ex, st["lookup_table"])
        ex_map[key] = ex
    return fv_map[key], ex_map[key]


def eval_generator_batch(batch):
    """Evaluate a batch of generator ASTs against all M's; returns kill bitmasks,
    per-formula results, exactness metrics and refusals."""
    st = _STATE
    ms = st["ms"]
    train_pos = st["train_pos"]
    heldout_pos = st["heldout_pos"]
    out = []
    for gidx, ast in batch:
        train_mask = 0
        heldout_mask = 0
        per_m = {}
        refusals = 0
        sizes = []
        for mid, M in enumerate(ms):
            phi, refusal = apply_generator(ast, M["probe_answers"], st)
            if phi is None:
                refusals += 1
                per_m[mid] = dict(refusal=refusal)
                continue
            n, cl = phi
            key = (n, tuple(cl))
            fv, ex = get_fv_exact(st, key)
            pred = M["fn"](fv)
            killed = int(pred != ex)
            if mid in train_pos:
                train_mask |= killed << train_pos[mid]
            else:
                heldout_mask |= killed << heldout_pos[mid]
            sizes.append((n, len(cl)))
            per_m[mid] = dict(n=n, m=len(cl), exact=ex, pred=pred,
                              additive_error=pred - ex, killed=bool(killed),
                              formula_key=[key[0], list(key[1])])
        out.append(dict(gidx=gidx, ast=ast, desc_str=generator_ast_str(ast),
                        bits=generator_desc_bits(ast), cost=generator_cost(ast),
                        train_mask=train_mask, heldout_mask=heldout_mask,
                        train_kills=train_mask.bit_count(),
                        heldout_kills=heldout_mask.bit_count(),
                        refusals=refusals,
                        mean_n=(sum(x[0] for x in sizes) / len(sizes) if sizes else 0),
                        mean_m=(sum(x[1] for x in sizes) / len(sizes) if sizes else 0),
                        per_m=per_m))
    return out


# ==========================================================================
# SECTION 6 -- MAIN DRIVER
# ==========================================================================
def main():
    T0 = time.time()
    print("ROOM 63: fixed budget declared before first run:", BUDGET, flush=True)
    ground, t_ground = build_exhaustive_ground()
    for n in (3, 4):
        print("GROUND n=%d: %d formulas, count hist %s" %
              (n, ground[n]["n_formulas"], ground[n]["hist"]), flush=True)
    lookup_table = build_lookup_table(ground)

    bank, fam_index, probe_ids = build_bank_with_ground(ground)
    fam_rep = {}
    for fam in FAMILY_IDS:
        # shortest formula in family (by clauses then n) as family representative
        fam_rep[fam] = min(fam_index[fam], key=lambda fid: (bank[fid]["m"], bank[fid]["n"], fid))
    print("BANK: %d formulas in 6 families; probe set %d" %
          (len(bank), len(probe_ids)), flush=True)
    for fam in FAMILY_IDS:
        ids = fam_index[fam]
        print("  family %-24s: %2d formulas, counts %s" %
              (fam, len(ids), sorted({bank[i]["exact"] for i in ids})[:12]), flush=True)

    # feature cache for all bank formulas (M-equivalence probe + evaluation)
    def fv_of_formula(n, cl_idx):
        ex = exact_sat(n, cl_idx)
        return feature_vector(n, cl_idx, ex, lookup_table), ex

    bank_fv = {}
    bank_exact = {}
    for rec in bank:
        key = (rec["n"], tuple(rec["clauses"]))
        fv, ex = fv_of_formula(rec["n"], rec["clauses"])
        assert ex == rec["exact"]
        bank_fv[key] = fv
        bank_exact[key] = ex

    # M-equivalence probe: 32 formulas spanning bank, deterministic order
    equiv_ids = []
    for fam in FAMILY_IDS:
        equiv_ids.extend(fam_index[fam][:6])
    equiv_ids = sorted(set(equiv_ids))[:BUDGET["M_probe_for_equivalence"]]
    eval_fv = [bank_fv[(bank[i]["n"], tuple(bank[i]["clauses"]))] for i in equiv_ids]

    tM = time.time()
    reps, m_gen_stats = enumerate_m_population(eval_fv)
    ms, fam_order = select_m_population(reps)
    train_ids = frozenset(r["mid"] for r in ms if r["split"] == "train")
    heldout_ids = frozenset(r["mid"] for r in ms if r["split"] == "heldout")
    probe_bank = [bank[i] for i in probe_ids]
    for r in ms:
        r["fn"] = compile_m(r["ast"])
        r["probe_answers"] = [r["fn"](bank_fv[(p["n"], tuple(p["clauses"]))])
                              for p in probe_bank]
    t_m = time.time() - tM
    print("M POPULATION: %d generated ASTs -> %d equivalence classes -> %d selected "
          "(train %d, held-out %d) in %.2fs" %
          (m_gen_stats["total_asts"], m_gen_stats["n_equivalence_classes"],
           len(ms), len(train_ids), len(heldout_ids), t_m), flush=True)
    print("  train families:", [f for f in fam_order
                                if any(r["primary_family"] == f and r["split"] == "train"
                                       for r in ms)], flush=True)
    print("  held-out families:", [f for f in fam_order
                                   if any(r["primary_family"] == f and r["split"] == "heldout"
                                          for r in ms)], flush=True)

    # evaluation formula bank: per-formula exactness axis (addendum 3)
    eval_bank = [bank[i] for i in sorted(set(equiv_ids + probe_ids))]
    print("EVAL BANK: %d formulas (stratified, per-formula exactness axis)" %
          len(eval_bank), flush=True)

    g_asts, g_gen_stats = enumerate_generator_asts()
    print("GENERATOR ENUMERATION: %d ASTs %s" % (len(g_asts), g_gen_stats), flush=True)

    # package worker state
    fv_by_formula = dict(bank_fv)
    exact_by_formula = dict(bank_exact)
    st = dict(ground={n: dict(count_index=ground[n]["count_index"])
                      for n in (3, 4)},
              bank=bank, fam_rep=fam_rep, probe_ids=probe_ids,
              ms=[{k: v for k, v in r.items() if k != "fn"} for r in ms],
              fv_by_formula=fv_by_formula, exact_by_formula=exact_by_formula,
              lookup_table=lookup_table,
              train_ids=train_ids, heldout_ids=heldout_ids)
    with open(STATE_PKL, "wb") as fh:
        pickle.dump(st, fh, protocol=pickle.HIGHEST_PROTOCOL)

    # wall-time cap enforced on pool.map
    t_eval = time.time()
    batches = [[(i + j, a) for j, a in enumerate(g_asts[i:i + 8])]
               for i in range(0, len(g_asts), 8)]
    results = []
    timed_out = False
    if BUDGET["workers"] > 1:
        with mp.Pool(processes=BUDGET["workers"], initializer=init_worker,
                     initargs=(STATE_PKL,)) as pool:
            async_res = pool.map_async(eval_generator_batch, batches)
            try:
                for chunk in async_res.get(timeout=max(1.0, BUDGET["wall_time_cap_s"]
                                                      - (time.time() - T0))):
                    results.extend(chunk)
            except mp.TimeoutError:
                timed_out = True
                print("WALL CAP FIRED: generators evaluated so far = %d" %
                      len(results) * 8, flush=True)
                pool.terminate()
    else:
        init_worker(STATE_PKL)
        for b in batches:
            results.extend(eval_generator_batch(b))
    t_eval_s = time.time() - t_eval

    # behavior-vector dedup over TRAIN kill masks; ONE representative per class
    # (shortest description bits), recording choice and class size [addendum 2].
    dedup = {}
    for r in results:
        v = r["train_mask"]
        prev = dedup.get(v)
        if prev is None:
            r["behavior_class_size"] = 1
            dedup[v] = r
        else:
            prev["behavior_class_size"] += 1
            if (r["bits"], r["cost"], r["desc_str"]) < (prev["bits"], prev["cost"],
                                                        prev["desc_str"]):
                r["behavior_class_size"] = prev["behavior_class_size"]
                dedup[v] = r
    reps_g = sorted(dedup.values(),
                    key=lambda r: (-r["train_kills"], r["bits"], r["desc_str"]))

    # Pareto front: (train kill rate UP, formula size DOWN, desc bits DOWN)
    pareto = []
    for r in reps_g:
        sz = (r["mean_n"], r["mean_m"])
        dominated = any(
            (o["train_kills"] >= r["train_kills"]
             and o["mean_n"] <= sz[0] and o["mean_m"] <= sz[1]
             and o["bits"] <= r["bits"])
            and (o["train_kills"] > r["train_kills"]
                 or o["mean_n"] < sz[0] or o["mean_m"] < sz[1]
                 or o["bits"] < r["bits"])
            for o in reps_g if o is not r)
        r["pareto"] = not dominated
        if not dominated:
            pareto.append(r)
    pareto.sort(key=lambda r: (-r["train_kills"], r["bits"], r["mean_m"]))

    ntrain = len(train_ids)
    nheld = len(heldout_ids)
    memorized = [r for r in reps_g if r["train_kills"] > 0 and r["heldout_kills"] == 0]
    best_held = max((r["heldout_kills"] for r in reps_g), default=0)

    print("GENERATOR DEDUP: %d evaluated -> %d train-behavior classes; "
          "Pareto %d; memorized %d; best held-out kills %d/%d" %
          (len(results), len(reps_g), len(pareto), len(memorized), best_held, nheld),
          flush=True)
    print("  evaluation %.2fs; total %.2fs (cap %.1fs, timed_out=%s)" %
          (t_eval_s, time.time() - T0, BUDGET["wall_time_cap_s"], timed_out), flush=True)

    # ---- Unbundled [C] + per-formula exactness axis (addendum 3) ----
    exactness_by_family = {}
    max_abs_error = 0
    total_pairs = 0
    exact_pairs = 0
    for r in results:
        for mid, d in r["per_m"].items():
            if "additive_error" in d:
                total_pairs += 1
                if d["additive_error"] == 0:
                    exact_pairs += 1
                max_abs_error = max(max_abs_error, abs(d["additive_error"]))
    # exactness on eval_bank per M (binary exactness per formula)
    m_exactness = {}
    for M in ms:
        ex_cnt = 0
        per_fam = {}
        errs = []
        for p in eval_bank:
            fv = bank_fv[(p["n"], tuple(p["clauses"]))]
            pred = M["fn"](fv)
            ok = (pred == p["exact"])
            ex_cnt += int(ok)
            errs.append(abs(pred - p["exact"]))
            fe = per_fam.setdefault(p["family"], dict(n=0, exact=0, max_err=0))
            fe["n"] += 1
            fe["exact"] += int(ok)
            fe["max_err"] = max(fe["max_err"], abs(pred - p["exact"]))
        m_exactness[M["mid"]] = dict(exact_formulas=ex_cnt,
                                     total_formulas=len(eval_bank),
                                     exact_rate=ex_cnt / len(eval_bank),
                                     max_additive_error=max(errs),
                                     by_family=per_fam)

    # held-out failure witnesses for top Pareto generators
    failure_witnesses = []
    for r in pareto[:8]:
        survivors = []
        for mid in sorted(heldout_ids):
            d = r["per_m"].get(mid, {})
            if not d.get("killed", False):
                survivors.append(dict(mid=mid, source=ms[mid]["source"],
                                      refusal=d.get("refusal"),
                                      pred=d.get("pred"), exact=d.get("exact"),
                                      additive_error=d.get("additive_error"),
                                      formula=d.get("formula_key")))
        failure_witnesses.append(dict(generator=r["desc_str"], bits=r["bits"],
                                      train_kills=r["train_kills"],
                                      heldout_kills=r["heldout_kills"],
                                      ntrain=ntrain, nheld=nheld,
                                      heldout_survivors=survivors))

    # structural attribution: which M structural families are killed most
    family_kill = {}
    for fam in fam_order:
        mids = [r["mid"] for r in ms if r["primary_family"] == fam]
        killed_any = sum(1 for mid in mids
                         if any(r["per_m"].get(mid, {}).get("killed", False)
                                for r in reps_g))
        family_kill[fam] = dict(n_M=len(mids), killed_by_at_least_one_gen=killed_any,
                                kill_rate=killed_any / len(mids) if mids else 0.0)

    # room 47 C2 anchor: k=15 unrealizable at t=4 over 43,146 union masks
    G4 = ground[4]
    k15_anchor = dict(t=4, pool_size=G4["pool_size"],
                      union_masks_2_32_minus_1=(1 << G4["pool_size"]) - 1,
                      enumerated_formulas_le_6_clauses=G4["n_formulas"],
                      count_15_realizable=15 in G4["count_index"],
                      count_hist=G4["hist"])

    # ---- refusal breakdown + DIAG (CountDelayedDiagonal) statistics ----
    refusal_breakdown = {}
    diag_stats = dict(n_asts=0, refusals=0, kills=0, heldout_kills=0, best=None)
    constructed_formula = {}
    for r in results:
        is_diag = r["ast"][0] == "diag"
        if is_diag:
            diag_stats["n_asts"] += 1
            diag_stats["refusals"] += r["refusals"]
            diag_stats["kills"] += r["train_kills"] + r["heldout_kills"]
            diag_stats["heldout_kills"] += r["heldout_kills"]
            if diag_stats["best"] is None or r["heldout_kills"] > diag_stats["best"][0]:
                diag_stats["best"] = (r["heldout_kills"], r["desc_str"], r["refusals"])
        for mid, d in r["per_m"].items():
            if "refusal" in d:
                refusal_breakdown[d["refusal"]] = refusal_breakdown.get(d["refusal"], 0) + 1
            else:
                fkey = (d["formula_key"][0], tuple(d["formula_key"][1]))
                fe = constructed_formula.setdefault(
                    fkey, dict(n=fkey[0], m=len(fkey[1]), exact=d["exact"],
                               family=next((p["family"] for p in bank
                                            if (p["n"], tuple(p["clauses"])) == fkey),
                                           "constructed"),
                               evaluations=0, kills=0, exact_hits=0, max_err=0))
                fe["evaluations"] += 1
                fe["kills"] += int(d["killed"])
                fe["exact_hits"] += int(d["additive_error"] == 0)
                fe["max_err"] = max(fe["max_err"], abs(d["additive_error"]))
    for fe in constructed_formula.values():
        fe["kill_rate"] = fe["kills"] / fe["evaluations"]
    constructed_formula_rows = [
        dict(clauses=list(k[1]), **v)
        for k, v in sorted(constructed_formula.items(),
                           key=lambda kv: (-kv[1]["kill_rate"], kv[0][0], kv[0][1]))]
    diag_stats["best"] = list(diag_stats["best"]) if diag_stats["best"] else None

    # ---- per-formula kill rates on the stratified eval bank (constant-H view) ----
    per_formula_bank = []
    for p in eval_bank:
        fv = bank_fv[(p["n"], tuple(p["clauses"]))]
        kills = sum(1 for M in ms if M["fn"](fv) != p["exact"])
        errs = [abs(M["fn"](fv) - p["exact"]) for M in ms]
        per_formula_bank.append(dict(fid=p["fid"], family=p["family"], n=p["n"],
                                     m=p["m"], exact=p["exact"], note=p["note"],
                                     n_M=len(ms), kills=kills,
                                     kill_rate=kills / len(ms),
                                     exact_M=len(ms) - kills,
                                     max_additive_error=max(errs)))

    out = dict(
        budget=BUDGET,
        budget_frozen_before_first_run=True,
        wall_s=round(time.time() - T0, 2),
        t_ground_s=round(t_ground, 2),
        t_m_s=round(t_m, 2),
        t_generator_eval_s=round(t_eval_s, 2),
        wall_cap_fired=timed_out,
        ground={str(n): dict(n_formulas=ground[n]["n_formulas"],
                             pool_size=ground[n]["pool_size"],
                             hist=ground[n]["hist"])
                for n in (3, 4)},
        room47_c2_anchor=k15_anchor,
        bank=dict(n_formulas=len(bank),
                  families={f: dict(n=len(fam_index[f]),
                                    counts=sorted({bank[i]["exact"] for i in fam_index[f]}))
                            for f in FAMILY_IDS},
                  probe_ids=probe_ids,
                  probe_formulas=[dict(fid=p["fid"], family=p["family"], n=p["n"],
                                       m=p["m"], exact=p["exact"], note=p["note"])
                                  for p in probe_bank]),
        m_generation=m_gen_stats,
        m_population=[dict(mid=r["mid"], source=r["source"], bits=r["bits"],
                           cost=r["cost"], class_size=r["class_size"],
                           primary_family=r["primary_family"], split=r["split"],
                           probe_answers=r["probe_answers"],
                           exactness_on_eval_bank=m_exactness[r["mid"]])
                      for r in ms],
        m_families_order=fam_order,
        eval_bank=[dict(fid=p["fid"], family=p["family"], n=p["n"], m=p["m"],
                        exact=p["exact"], note=p["note"]) for p in eval_bank],
        generator_generation=g_gen_stats,
        generator_evaluated=len(results),
        generator_behavior_classes=len(reps_g),
        memorized_generator_count=len(memorized),
        pareto_front=[dict(desc_str=r["desc_str"], bits=r["bits"], cost=r["cost"],
                           train_kills=r["train_kills"], heldout_kills=r["heldout_kills"],
                           ntrain=ntrain, nheld=nheld,
                           generalization_gap=(r["train_kills"] / ntrain
                                               - r["heldout_kills"] / nheld),
                           mean_n=r["mean_n"], mean_m=r["mean_m"],
                           refusals=r["refusals"],
                           behavior_class_size=r["behavior_class_size"])
                      for r in pareto],
        top_generators_by_heldout=[dict(desc_str=r["desc_str"], bits=r["bits"],
                                        train_kills=r["train_kills"],
                                        heldout_kills=r["heldout_kills"],
                                        refusals=r["refusals"],
                                        behavior_class_size=r["behavior_class_size"])
                                   for r in sorted(reps_g, key=lambda r: -r["heldout_kills"])[:10]],
        failure_witnesses=failure_witnesses,
        family_kill_attribution=family_kill,
        refusal_breakdown=refusal_breakdown,
        diag_stats=diag_stats,
        constructed_formula_kill_table=constructed_formula_rows[:40],
        constructed_formula_distinct=len(constructed_formula),
        per_formula_eval_bank_kill_rates=per_formula_bank,
        equivalence_convention=dict(
            representative_rule="one representative per observational-equivalence "
                                "class, shortest by description bits (tie: lexicographic AST)",
            M_equivalence_probe_size=BUDGET["M_probe_for_equivalence"],
            H_equivalence="train kill bitmask over the 34 train M's",
            M_total_asts=m_gen_stats["total_asts"],
            M_classes=m_gen_stats["n_equivalence_classes"],
            H_total_asts=len(results),
            H_classes=len(reps_g),
            H_largest_class=max((r["behavior_class_size"] for r in reps_g), default=0)),
        exactness_axis=dict(total_M_formula_pairs=total_pairs,
                            exact_pairs=exact_pairs,
                            exact_rate=exact_pairs / total_pairs if total_pairs else 0,
                            max_abs_error=max_abs_error,
                            eval_bank_size=len(eval_bank),
                            per_M_exact_formulas={str(k): v["exact_formulas"]
                                                  for k, v in m_exactness.items()}),
    )
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
    print("WROTE", OUT_JSON, flush=True)
    print("NO PROOF CLAIM. Census-completion + falsification tool only.", flush=True)


if __name__ == "__main__":
    main()
