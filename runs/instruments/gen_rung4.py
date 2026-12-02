"""Generate Rung4.lean: rung four - the 10-point antichecker A7 vs 4-term DNFs.

From run 190's LP certificate: nu* = 5 > 4 via five mutually OFF-separated ON points.
For each ON pair, every cube covering both contains a FIXED off point (differing positions
force Lit.any; the tightest cube covers the target off point, and any co-covering cube is a
subcube of the tightest that still fixes the agreed bits, so it covers the target too).
The pigeonhole: 5 points in 4 cubes forces a shared cube; the geometry puts an off point
inside it; the DNF errs."""
from pathlib import Path

F, T = False, True

def bl(bs):
    return "[" + ", ".join("true" if b else "false" for b in bs) + "]"

# the five certified ON points (the LP's weight-1 set) and the five OFF points
ON = {
    'a':  [F,T,F,F,F,F,F,F],
    'b':  [T,F,F,F,F,F,F,T],
    'a2': [T,F,T,F,F,T,F,F],
    'a3': [T,F,T,F,T,F,F,F],
    'a4': [T,T,T,F,F,F,T,F],
}
OFF = {
    'fls': [F,F,F,F,F,F,F,F],
    'o2':  [T,F,T,F,F,F,F,F],
    'o3':  [F,F,F,T,F,F,F,F],
    'o4':  [F,F,F,F,T,F,F,F],
    'o5':  [T,T,F,F,F,F,F,F],
}
ONAMES = list(ON)
OFFNAMES = list(OFF)

def tightest(x, y):
    return ['*' if x[i] != y[i] else x[i] for i in range(len(x))]

def covers(pat, x):
    return all(pat[i] in ('*', x[i]) for i in range(len(pat)))

# per pair: the fixed off-point target; pairs already proven in Rung2/Rung3 reuse those names
EXISTING = {('a', 'a2'): 'geo_a_a2', ('a', 'a3'): 'geo_a_a3', ('a2', 'a3'): 'geo_a2_a3'}
PAIR_TARGET = {}
for i in range(len(ONAMES)):
    for j in range(i + 1, len(ONAMES)):
        xi, xj = ONAMES[i], ONAMES[j]
        tc = tightest(ON[xi], ON[xj])
        tgts = [nm for nm in OFFNAMES if covers(tc, OFF[nm])]
        assert tgts, ("no off target for the pair - the pair is co-coverable!", xi, xj, tc)
        PAIR_TARGET[(xi, xj)] = tgts[0]
NEW_PAIRS = [k for k in PAIR_TARGET if k not in EXISTING]
print("pair targets:")
for k, v in PAIR_TARGET.items():
    print("  ", k, "->", v, "(existing lemma)" if k in EXISTING else "(new)")

def pointwise_term(p, q):
    s = "Pointwise3.nil"
    tight = tightest(p, q)
    for i in reversed(range(8)):
        if p[i] != q[i]:
            proof = "p3_ne Bool.false_ne_true" if p[i] == F else "p3_ne (fun h => Bool.false_ne_true h.symm)"
        else:
            proof = "p3_eq rfl"
        s = f"Pointwise3.cons ({proof}) ({s})"
    return s

L = []
L.append("import LeanReceipts.Rung3")
L.append("")
L.append("/-!")
L.append("# RUNG FOUR: the 10-point antichecker A7 vs 4-term DNFs - the dual certificate, proven")
L.append("")
L.append("From run 190's LP certificate: nu* = 5 > 4 - five ON points (a, b='10000001', a2, a3,")
L.append("a4='11100010') that are PAIRWISE non-co-coverable: every subcube covering two of them")
L.append("contains one of the five OFF points (FALSE, OFF2='10100000', OFF3='00000100',")
L.append("OFF4='00001000', OFF5='11000000'). The pigeonhole: 5 points in 4 cubes forces a shared")
L.append("cube; the geometry puts an OFF point inside it; the DNF errs. The dual weights are")
L.append("integral (each 1), so the mass argument is exact: 5 > 4.")
L.append("")
L.append("The machinery: geo_gen (Rung2.lean) for the ten pairwise geometry lemmas; dnf_split4 for")
L.append("the four-cube cover disjunction; one parameterized err lemma; the generated pigeonhole")
L.append("tree (5 points, 4 cubes - every assignment hits a shared cube).")
L.append("-/")
L.append("")

# ---------- the seven NEW pairwise geometry lemmas (the other three exist in Rung2/Rung3) ----------
for (xi, xj) in NEW_PAIRS:
    p, q = ON[xi], ON[xj]
    tgt_name = PAIR_TARGET[(xi, xj)]
    r = OFF[tgt_name]
    nm = f"geo_{xi}_{xj}"
    L.append(f"/-- GEOMETRY (pair {xi} / {xj}): a cube covering both contains {tgt_name}. -/")
    L.append(f"theorem {nm} (c : List Lit)")
    L.append(f"    (h1 : termSat c {bl(p)} = true)")
    L.append(f"    (h2 : termSat c {bl(q)} = true) :")
    L.append(f"    termSat c {bl(r)} = true :=")
    L.append(f"  geo_gen c {bl(p)} {bl(q)} {bl(r)} h1 h2 (by rfl) ({pointwise_term(p, q)})")
    L.append("")

# ---------- the A7 membership facts ----------
L.append("/-- The ten A7 membership facts (the points written as in A7's definition). -/")
mem = {
    'a':   "false :: true :: List.replicate 6 false",
    'b':   "true :: false :: false :: false :: false :: false :: false :: true :: []",
    'a2':  "true :: false :: true :: false :: false :: true :: List.replicate 2 false",
    'a3':  "true :: false :: true :: false :: true :: List.replicate 3 false",
    'a4':  "true :: true :: true :: false :: false :: false :: true :: false :: []",
    'fls': "List.replicate 8 false",
    'o2':  "true :: false :: true :: List.replicate 5 false",
    'o3':  "false :: false :: false :: true :: List.replicate 4 false",
    'o4':  "false :: false :: false :: false :: true :: List.replicate 3 false",
    'o5':  "true :: true :: List.replicate 6 false",
}
for nm, form in mem.items():
    L.append(f"theorem a7_{nm}_mem : {form} \u2208 A7 := by simp [A7]")
L.append("")

# ---------- dnf_split4 ----------
L.append("/-- dnf_split4: a DNF correct on an ON point covers it from one of its four cubes. -/")
L.append("theorem dnf_split4 (p1 p2 p3 p4 : List Lit) (s : List Bool)")
L.append("    (hcorr : Correct4 p1 p2 p3 p4) (hmem : s \u2208 A7) (hs : satOfBits s = true) :")
L.append("    termSat p1 s = true \u2228 termSat p2 s = true \u2228 termSat p3 s = true \u2228 termSat p4 s = true := by")
L.append("  have hx := hcorr s hmem")
L.append("  rw [hs] at hx")
L.append("  simp only [dnfVal, List.any_cons, List.any_nil] at hx")
L.append("  cases hb1 : termSat p1 s with")
L.append("  | true => exact Or.inl rfl")
L.append("  | false =>")
L.append("    simp only [hb1, Bool.false_or] at hx")
L.append("    cases hb2 : termSat p2 s with")
L.append("    | true => exact Or.inr (Or.inl rfl)")
L.append("    | false =>")
L.append("      simp only [hb2, Bool.false_or] at hx")
L.append("      cases hb3 : termSat p3 s with")
L.append("      | true => exact Or.inr (Or.inr (Or.inl rfl))")
L.append("      | false =>")
L.append("        simp only [hb3, Bool.false_or] at hx")
L.append("        cases hb4 : termSat p4 s with")
L.append("        | true => exact Or.inr (Or.inr (Or.inr rfl))")
L.append("        | false => simp [hb4] at hx")
L.append("")

# ---------- the parameterized err lemma ----------
L.append("/-- The err on any OFF point of A7 (the 4-term DNF says true where the label is false). -/")
L.append("theorem err4 (p1 p2 p3 p4 : List Lit) (s : List Bool)")
L.append("    (hs : satOfBits s = false) (hmem : s \u2208 A7)")
L.append("    (hcov : dnfVal [p1, p2, p3, p4] s = true)")
L.append("    (hcorr : Correct4 p1 p2 p3 p4) : False := by")
L.append("  have h := hcorr s hmem")
L.append("  rw [hs] at h")
L.append("  simp [hcov] at h")
L.append("")

# ---------- the pigeonhole tree: 5 points, 4 cubes ----------
PIDX = {nm: i for i, nm in enumerate(ONAMES)}
def find_pair(assign):
    for i in range(len(assign)):
        for j in range(i + 1, len(assign)):
            if assign[i] == assign[j]:
                return (i, j)
    return None

def close(pair, assign, ind, out):
    i, j = pair
    c = assign[i]
    xi, xj = ONAMES[i], ONAMES[j]
    tgt = PAIR_TARGET[(xi, xj)]
    geoname = EXISTING.get((xi, xj), f"geo_{xi}_{xj}")
    out.append(ind + f"have geo := {geoname} p{c+1} h{i}{c} h{j}{c}")
    out.append(ind + f"exact err4 p1 p2 p3 p4 {bl(OFF[tgt])} a7_{tgt}_false a7_{tgt}_mem")
    out.append(ind + f"    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")

def emit_cases(idx, assign, varname, level, ind, out):
    out.append(ind + f"cases {varname} with")
    out.append(ind + f"| inl h{idx}{level} =>")
    node(idx + 1, assign + [level], ind + "  ", out)
    if level < 2:
        rest = f"t{idx}{level}"
        out.append(ind + f"| inr {rest} =>")
        emit_cases(idx, assign, rest, level + 1, ind + "  ", out)
    else:
        out.append(ind + f"| inr h{idx}3 =>")
        node(idx + 1, assign + [3], ind + "  ", out)

def cases_block(idx, assign, ind, out):
    emit_cases(idx, assign, f"hon{idx+1}", 0, ind, out)

def node(idx, assign, ind, out):
    pair = find_pair(assign)
    if pair is not None:
        close(pair, assign, ind, out)
        return
    if idx == 5:
        out.append(ind + "exact absurd rfl (by decide)")
        return
    cases_block(idx, assign, ind, out)

L.append("/-- The err helper hypotheses: the five OFF labels. -/")
for nm in OFFNAMES:
    L.append(f"theorem a7_{nm}_false : satOfBits {bl(OFF[nm])} = false :=")
    L.append(f"  by simp [satOfBits, parseLen, parseLenF, satF, evalF]")
L.append("")
L.append("/-- The pigeonhole: 5 certified ON points in 4 cubes - some cube covers two of them,")
L.append("the geometry puts an OFF point inside that cube, the DNF errs on it. The case tree is")
L.append("generated (every assignment of the five points to the four cubes hits a shared cube). -/")
L.append("theorem rung4_false (p1 p2 p3 p4 : List Lit) (hcorr : Correct4 p1 p2 p3 p4) : False := by")
on_b, nf_b, a2_b, a3_b, a4_b = ON['a'], ON['b'], ON['a2'], ON['a3'], ON['a4']
for k, (nm, bits) in enumerate([('a', on_b), ('b', nf_b), ('a2', a2_b), ('a3', a3_b), ('a4', a4_b)]):
    L.append(f"  have hon{k+1} := dnf_split4 p1 p2 p3 p4 {bl(bits)} hcorr a7_{nm}_mem")
    L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
node(0, [], "  ", L)
L.append("")
L.append("/-- THE RUNG-FOUR RECEIPT: no 4-term DNF is correct on A7. -/")
L.append("theorem receipt_rung4 : ReceiptRung4 :=")
L.append("  fun p1 p2 p3 p4 _ _ _ _ hc => rung4_false p1 p2 p3 p4 hc")
L.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung4.lean').write_text(
    "\n".join(L), encoding='utf-8')
print("Rung4.lean generated:", len(L), "lines")
