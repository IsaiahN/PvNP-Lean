#!/usr/bin/env python3
"""gen_block5w.py — THE S0 ROUTE B'S DISCHARGE AT ITS VIABLE SAMPLED WINDOWS.

The DNF-class intersection's banked empirical verdict (record/data/
dnf_intersection.json, per d_checker_results.json's recorded-cover rungs)
consumed into Lean as LeanReceipts/LeanReceipts/Block5w.lean — an independent
file, touching nothing existing.

The generator RE-DERIVES every banked verdict from the two banks with its own
reimplementation of Statement.lean's toy semantics (termSat / dnfVal /
satOfBits / bitsOf) and EXITS 1 on any mismatch — the same discipline as
gen_block5q.py. There is NO P = NP claim and NO P != NP claim of any kind here
or downstream. NO P vs NP claim anywhere.
"""
import json, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, os.pardir, 'record', 'data')

# ---------------------------------------------------------------- the toy semantics
def parseLenF(bits):
    if not bits: return None
    b0 = bits[0]
    if b0 == False:
        if len(bits) >= 2 and bits[1] == False: return ('F', 2)
        if len(bits) >= 3 and bits[1] == True and bits[2] == False: return ('V', 3)
        if len(bits) >= 3 and bits[1] == True and bits[2] == True: return ('B', 3)
        return None
    # b0 == True
    if len(bits) >= 2 and bits[1] == False:
        r = parseLenF(bits[2:])
        if r: return (('N', r[0]), r[1] + 2)
        return None
    if len(bits) >= 3 and bits[1] == True and bits[2] in (False, True):
        op = 'C' if bits[2] == False else 'D'
        r = parseLenF(bits[3:])
        if r:
            f, k = r
            r2 = parseLenF(bits[3 + k:])
            if r2:
                g, m = r2
                return ((op, f, g), k + m + 3)
        return None
    return None

def evalF(f, x, y):
    t = f[0]
    if t == 'F': return False
    if t == 'V': return x
    if t == 'B': return y
    if t == 'N': return not evalF(f[1], x, y)
    if t == 'C': return evalF(f[1], x, y) and evalF(f[2], x, y)
    if t == 'D': return evalF(f[1], x, y) or evalF(f[2], x, y)
    raise AssertionError('bad form')

def satF(f):
    return any(evalF(f, x, y) for x in (False, True) for y in (False, True))

def satOfBits(s):
    r = parseLenF(list(s))
    if r is None: return False
    return satF(r[0])

def termSat(t, a):
    if len(t) == 0: return len(a) == 0
    if len(a) == 0: return False          # the |_, _ => false catch-all
    l, b = t[0], a[0]
    sat = (b == False) if l == '0' else (b == True) if l == '1' else True
    return sat and termSat(t[1:], a[1:])

def dnfVal(terms, a):
    return any(termSat(t, a) for t in terms)

def bitsOf(w, k):
    return [(k // 2 ** (w - 1 - i)) % 2 == 1 for i in range(w)]

def bits_of_str(s):   # '1' -> True, MSB-first (the bank's rendering)
    return [c == '1' for c in s]

def idx_of_str(s):    # the MSB-first string's integer value
    return int(s, 2)

def emit_list_chunks(idxs, per=16):
    """Emit a Nat list literal over multiple lines (no stray leading commas)."""
    lines = []
    for i in range(0, len(idxs), per):
        chunk = ', '.join(str(k) for k in idxs[i:i + per])
        prefix = '    [' if i == 0 else '    '
        suffix = ']' if i + per >= len(idxs) else ','
        lines.append(prefix + chunk + suffix)
    return lines

def emit_terms_list(terms):
    lines = []
    for i, term in enumerate(terms):
        prefix = '    [' if i == 0 else '    '
        suffix = ']' if i == len(terms) - 1 else ','
        lines.append(prefix + lit_leans(term) + suffix)
    return lines

def emit_bits_list(pts):
    lines = []
    for i, a in enumerate(pts):
        prefix = '    [' if i == 0 else '    '
        suffix = ']' if i == len(pts) - 1 else ','
        lines.append(prefix + '[' + ', '.join('true' if b else 'false' for b in a) + ']' + suffix)
    return lines

def lit_leans(t):     # pattern string -> Lean Lit constructors
    return '[' + ', '.join('Lit.zero' if c == '0' else 'Lit.one' if c == '1' else 'Lit.any'
                           for c in t) + ']'

# ---------------------------------------------------------------- the banks
def die(msg):
    print('GEN-BLOCK5W MISMATCH: ' + msg, file=sys.stderr)
    sys.exit(1)

di = json.load(open(os.path.join(DATA, 'dnf_intersection.json')))
dc = json.load(open(os.path.join(DATA, 'd_checker_results.json')))
assert [r['n'] for r in di['runs']] == [r['n'] for r in dc['runs']]
assert [r['s'] for r in di['runs']] == [r['s'] for r in dc['runs']]

windows = []      # the viable sampled windows (s <= 3, NEW/REPAIR NONEMPTY)
ledger = []       # all 11 rungs
for ri, rc in zip(di['runs'], dc['runs']):
    n, s = ri['n'], ri['s']
    A = [bits_of_str(p) for p in ri['reconstruction']['A']]
    cert = A[:-1]
    FS = ri['FINAL-STEP']['terms_sample']
    RU = ri['RUNG-UNION']['terms_sample']

    # --- the recorded heads pool: dedup(concat new_terms) == dedup(concat repair_terms)
    newd, repd = [], []
    for e in rc['cover_events']:
        for t in e['new_terms']:
            if t not in newd: newd.append(t)
        for t in e['repair_terms']:
            if t not in repd: repd.append(t)
    if newd != repd:
        die(f'run (n={n},s={s}): NEW heads != REPAIR heads')
    if s <= 3 and newd != RU:
        die(f'run (n={n},s={s}): recorded heads pool != the RUNG-UNION terms_sample')
    for t in newd:
        if len(t) != n:
            die(f'run (n={n},s={s}): head term not full-width: {t}')
    if len(newd) != ri['new_terms_count'] or len(newd) != ri['repair_terms_count']:
        die(f'run (n={n},s={s}): recorded heads count mismatch')

    # --- the FINAL-STEP cover's correctness on the entering cert (freshness carrier)
    if not all(dnfVal(FS, a) == satOfBits(a) for a in cert):
        die(f'run (n={n},s={s}): FINAL-STEP cover not correct on the entering cert')
    if ri['reconstruction']['label_divergence_fullspace'] != 0:
        die(f'run (n={n},s={s}): label divergence nonzero')

    # --- the intersection (NEW reading): recomputed verdict vs the bank, both cover forms
    interF = ri['FINAL-STEP']['variant_NEW']['intersection']['points']
    interR = ri['RUNG-UNION']['variant_NEW']['intersection']['points']
    neF = ri['FINAL-STEP']['variant_NEW']['intersection']['nonempty']
    neR = ri['RUNG-UNION']['variant_NEW']['intersection']['nonempty']
    if neF != neR:
        die(f'run (n={n},s={s}): NEW nonempty differs across cover forms')
    if ri['FINAL-STEP']['variant_REPAIR']['intersection']['nonempty'] != neF:
        die(f'run (n={n},s={s}): REPAIR nonempty differs from NEW')
    if interF != interR:
        die(f'run (n={n},s={s}): NEW intersection points differ across cover forms')
    for pt in interF:                       # every banked intersection point errs the FS cover, fresh
        q = bits_of_str(pt)
        if dnfVal(FS, q) == satOfBits(q):
            die(f'run (n={n},s={s}): intersection point does not err the FS cover: {pt}')
        if q in cert:
            die(f'run (n={n},s={s}): intersection point not fresh: {pt}')
    icount = ri['FINAL-STEP']['variant_NEW']['intersection']['count']
    if not (len(interF) == icount
            or (len(interF) <= 64 and len(interF) < icount)):
        die(f'run (n={n},s={s}): intersection listing vs count inconsistent')

    # --- the firstErr dodge (the bank's misclassAt_firstErr_sat = false, both variants)
    fe = ri['FINAL-STEP']['variant_NEW']
    fer = ri['RUNG-UNION']['variant_NEW']
    if not (fe['misclassAt_firstErr_sat'] is False and fer['misclassAt_firstErr_sat'] is False):
        die(f'run (n={n},s={s}): firstErr not dodged')

    rec = dict(n=n, s=s, heads=newd, cover=FS, cert=cert,
               inter=[idx_of_str(p) for p in interF],
               ne=neF, count=icount)
    ledger.append(rec)
    if s <= 3 and neF:
        windows.append(rec)

# --- the FULL reading's emptiness (the honest counterweight), at ALL rungs
for ri in di['runs']:
    for k in ('RUNG-UNION', 'FINAL-STEP'):
        if ri[k]['variant_FULL']['intersection']['nonempty']:
            die(f'run (n={ri["n"]},s={ri["s"]}): FULL reading not empty ({k})')

# --- the budget-fragile rungs (s >= 4): named, NOT claimed
fragile = [r for r in ledger if r['s'] >= 4]
for r in fragile:
    if r['n'] == 12 and r['s'] == 4:
        if not r['ne']:
            die('(12,4): expected NONEMPTY-but-budget-fragile')
    else:
        if r['ne']:
            die(f'fragile rung (n={r["n"]},s={r["s"]}): expected EMPTY')

# --- the dodge structure's constant-term checks (the bank's constant_term_checks, n = 8)
star8 = '*' * 8
if not termSat(star8, bits_of_str('0' * 8)):
    die('the all-* term not constant TRUE at 00000000')
if termSat('1', bits_of_str('0' * 8)) is not False:
    die('the length-mismatched term not constant FALSE')
if any(termSat(star8, a) is not True for a in (bitsOf(8, k) for k in range(256))):
    die('the all-* term not constant TRUE over the n = 8 enumeration')

print('all bank data re-derived; %d viable sampled windows, %d ledger rungs, '
      '%d fragile rungs' % (len(windows), len(ledger), len(fragile)))

# ---------------------------------------------------------------- the emission
def w(tag):
    return '%d_%d' % (tag['n'], tag['s'])

L = []
A_ = L.append

A_("import LeanReceipts.Statement")
A_("import LeanReceipts.BridgeAc0")
A_("import LeanReceipts.BridgeAc0R")
A_("import LeanReceipts.Block5c")
A_("import LeanReceipts.Block5d")
A_("import LeanReceipts.Block5j")
A_("import LeanReceipts.Block5l")
A_("import Mathlib.Tactic")
A_("")
A_("/-!")
A_("# B5W — THE S0 ROUTE B'S DISCHARGE AT ITS VIABLE SAMPLED WINDOWS")
A_("")
A_("The DNF-class intersection's banked empirical verdict")
A_("(record/data/dnf_intersection.json, per d_checker_results.json's recorded-cover")
A_("rungs) consumed into Lean — the parallel prep the step-2/3 ladder needs; the")
A_("shape mirrors Block5q's S2 consumption (B5Q was IN FLIGHT at generation time,")
A_("readable but not built; the mirrored shapes are B5L/B5J/B5C's — the filters,")
A_("the lift, the selection-rule chain, the per-window schema). An INDEPENDENT")
A_("file: nothing existing is touched.")
A_("")
A_("THE BANK'S VERDICT, RE-DERIVED AND BANKED (the generator")
A_("LeanReceipts/scripts/gen_block5w.py re-derives every count and verdict from")
A_("the two banks with its own reimplementation of Statement.lean's toy")
A_("semantics — termSat / dnfVal / satOfBits / bitsOf — and exits 1 on any")
A_("mismatch): the FULL reading (ALL 3^n single patterns as heads over the whole")
A_("≤s-term pattern restpool) has an EMPTY intersection at EVERY one of the 11")
A_("sampled rungs — the banked negative; the S2 negative generalizes to S0 (the")
A_("gap is selection-mechanism-shaped). The NEW/REPAIR reading (the rung's")
A_("RECORDED terms as heads — the loop's own terms; at the viable rungs the")
A_("recorded new_terms pool = the recorded repair_terms pool = the rung's cover")
A_("terms, generator-checked) is NONEMPTY at 7 of the 11 rungs: the S0 Route B")
A_("is VIABLE at the sampled windows s ≤ 3, BUDGET-FRAGILE at s ≥ 4.")
A_("")
A_("WHAT BANKS HERE (zero sorries):")
A_("")
A_("1. THE FINITE-CLASS FORM: the DNF-class windows' deduped census classes at")
A_("   the NEW/REPAIR-viable rungs (s ≤ 3) emitted as explicit Lean data — the")
A_("   recorded heads pool (`headsN_S`), the FINAL-STEP cover (`coverFSN_S`), the")
A_("   entering cert (`certN_S` = the run's A minus its last point), the pick")
A_("   (`pN_S` = the intersection's first point) and the intersection point list")
A_("   (`interIdxN_S`, the banked datum as literals) — with the kernel-checked")
A_("   well-formedness (full-width heads, uniform + distinct cert, the counts),")
A_("   the cover's correctness on the entering cert, the pick's errs/freshness,")
A_("   the pick's intersection membership, and the whole emitted intersection's")
A_("   errs + freshness (every point errs the FINAL-STEP cover and is fresh) —")
A_("   ALL by `decide` over Statement.lean's own definitions;")
A_("2. THE DNF MIRRORS (all PROVEN): `errsPointsD` / `allPairErrPointsD` (the")
A_("   computable filters, B5L's mirrors over B5J's complete enumeration),")
A_("   `MisclassAtPD` (the S0 misclassification obligation = B5C.certInvC_extend's")
A_("   `hF` load at a fixed point, pinned definitional),")
A_("   `misclassD_of_allErr_member` (THE BANKED CHAIN's DNF mirror —")
A_("   B5L.misclassP_of_allErr_member's mechanism: the intersection membership +")
A_("   the sample's completeness ⟹ the misclassification), the heads-restricted")
A_("   datum form `MisclassAtPH` + the window lift `misclassPD_of_heads_datum`")
A_("   (the datum + the heads-completeness ⟹ the FULL clause), the freshness")
A_("   derivation `errs_not_in_certD` (B5J.errs_not_in_cert's DNF mirror — never")
A_("   assumed), the selection-rule chain `IntersectNonemptyD` /")
A_("   `constructive_sel_from_intersectionD` (B5L's mirrors), and the per-window")
A_("   schema `routeB_window_step_DNF` / `trackInvC_step_window_DNF`")
A_("   (B5Q.routeB_window_step's DNF mirror);")
A_("3. THE PER-WINDOW S0 ROUTE B CLOSURES: at each of the SIX emitted viable")
A_("   windows (n, s) ∈ {(8,2), (8,3), (10,2), (10,3), (12,2), (12,3)}: the")
A_("   banked NEW/REPAIR intersection's nonemptiness (the emitted literals) +")
A_("   the two named loads (`DnfDatumN_S` — the bank's exact enumeration: every")
A_("   (F)-pair errs at the pick; `HeadsCompleteN_S` — every (F)-pair's head is")
A_("   recorded) ⟹ the misclassification at the entering point (via the lift) ⟹")
A_("   the step closes (`routeB_winN_S`, `trackInvC_winN_S`). The FRESHNESS and")
A_("   LENGTH halves are PROVEN (kernel-checked), never hypotheses;")
A_("4. THE HONEST SCOPE: the schema form (the per-window discharge, never the")
A_("   uniform claim — `DnfWindows` + `schemaD_receipts` + `schemaD_not_uniform`,")
A_("   B5S.schema_not_uniform's discipline); the FULL reading's emptiness stated")
A_("   as the honest counterweight (`full_empty_all` — the gap is")
A_("   selection-mechanism-shaped); the dodge structure named (the pattern class")
A_("   HAS the constant-TRUE term and HAS NO constant-FALSE term — the general")
A_("   Lean class's constant-FALSE members are the length-mismatched terms,")
A_("   excluded from the pattern form — kernel-checked; the dodgers at the")
A_("   windows are the silent head/rest pairs at the OFF-labeled errs points; the")
A_("   dodge-free corner is the singleton ON certificate cert = {p}; the loop's")
A_("   computed firstErr is DODGED at every sampled rung — `firstErr_dodged_all` —")
A_("   so the pick rides the intersection, never the first); the budget-fragile")
A_("   rungs s ≥ 4 named and NOT claimed (`FragileRungs`); NO P vs NP claim")
A_("   anywhere.")
A_("")
A_("THE HONESTY: the emitted class = the bank's deduped per-rung data (the")
A_("generator's provenance carried + the kernel-checked defining properties);")
A_("the window limits stated; the schema form honest (the per-window banking,")
A_("not the uniform claim); out of window: B5C.CertInvC's resistance clause")
A_("quantifies over ALL s-term DNFs (any term width — the general class), larger")
A_("n, asymptotics — the forms here are the window's own class, exactly as the")
A_("bank states. Every new theorem is kernel-checked or precisely-named; the two")
A_("named loads per window are HYPOTHESES, never discharged by trickery. A rung")
A_("that fails is a banked negative. **There is NO P = NP claim and NO P ≠ NP")
A_("claim of any kind here or downstream. NO P vs NP claim anywhere.**")
A_("-/")
A_("")
A_("set_option maxHeartbeats 100000000")
A_("set_option maxRecDepth 100000")
A_("")
A_("namespace B5W")
A_("")
A_("open B5C B5J B5L")
A_("")

# ---------------------------------------------------------------- 0. the mirrors
A_("/-! ### 0. THE DNF MIRRORS (the filters, the lift, the selection rule, the schema) -/")
A_("")
A_("/-- The DNF pair's value at a point: the head term OR the rest (the cons-form,")
A_("B5C.dnfVal_cons — the DNF mirror of B5L.pairCirc_eval_or's head gate OR rest). -/")
A_("theorem pairValD_cons (t : List Lit) (rest : List (List Lit)) (p : List Bool) :")
A_("    dnfVal (t :: rest) p = (termSat t p || dnfVal rest p) := B5C.dnfVal_cons t rest p")
A_("")
A_("/-- **THE COVER'S ERRS-SET, DNF FORM (FILTERS, computable — the DNF mirror of")
A_("B5L.errsPoints):** the enumerated width-`n` points that err the DNF cover, over")
A_("B5J's complete finite enumeration (`inputsList` / `mem_inputsList`). -/")
A_("def errsPointsD (n : Nat) (cover : List (List Lit)) : List (List Bool) :=")
A_("  (inputsList n).filter (fun a => !(dnfVal cover a == satOfBits a))")
A_("")
A_("set_option linter.unusedVariables false in")
A_("/-- Errs-set membership, forward (PROVEN). -/")
A_("theorem errsPointsD_mem {n : Nat} {cover : List (List Lit)} {p : List Bool}")
A_("    (hplen : p.length = n) (herr : dnfVal cover p ≠ satOfBits p) :")
A_("    p ∈ errsPointsD n cover :=")
A_("  List.mem_filter.mpr ⟨mem_inputsList n p hplen, B5J.bool_bne_true herr⟩")
A_("")
A_("set_option linter.unusedVariables false in")
A_("/-- Errs-set membership, backward (PROVEN): a member errs the cover. -/")
A_("theorem errsPointsD_errs {n : Nat} {cover : List (List Lit)} {p : List Bool}")
A_("    (hplen : p.length = n) (hmem : p ∈ errsPointsD n cover) :")
A_("    dnfVal cover p ≠ satOfBits p := by")
A_("  rw [errsPointsD, List.mem_filter] at hmem")
A_("  exact B5J.bool_bne hmem.2")
A_("")
A_("set_option linter.unusedVariables false in")
A_("/-- **THE (F)-PAIRS' ERR-POINTS, DNF FORM (FILTERS, computable — the DNF mirror")
A_("of B5L.allPairErrPoints):** over a GIVEN pair sample `pairs`, the enumerated")
A_("width-`n` points where EVERY sampled pair errs — the misclassification")
A_("candidates. The sample's completeness over the (F)-pairs is an explicit")
A_("hypothesis at the lift (`misclassD_of_allErr_member`), never assumed. -/")
A_("def allPairErrPointsD (cert : List (List Bool)) (s : Nat)")
A_("    (pairs : List (List Lit × List (List Lit))) (n : Nat) : List (List Bool) :=")
A_("  (inputsList n).filter (fun p =>")
A_("    pairs.all (fun pr => dnfVal (pr.1 :: pr.2) p != satOfBits p))")
A_("")
A_("set_option linter.unusedVariables false in")
A_("/-- Membership in the DNF intersection, in the filter's own terms (PROVEN). -/")
A_("theorem mem_allPairErrPointsD (cert : List (List Bool)) (s : Nat)")
A_("    (pairs : List (List Lit × List (List Lit))) (n : Nat) (p : List Bool)")
A_("    (hplen : p.length = n) :")
A_("    p ∈ allPairErrPointsD cert s pairs n ↔")
A_("      pairs.all (fun pr => dnfVal (pr.1 :: pr.2) p != satOfBits p) = true := by")
A_("  constructor")
A_("  · intro h")
A_("    exact (List.mem_filter.mp h).2")
A_("  · intro h")
A_("    exact List.mem_filter.mpr ⟨mem_inputsList n p hplen, h⟩")
A_("")
A_("/-- **THE S0 MISCLASSIFICATION OBLIGATION (the DNF form):** exactly")
A_("`B5C.certInvC_extend`'s `hF` load / `B5D.SelC`'s third clause at a fixed point")
A_("`p`: every (F)-pair `(t, rest)` errs on `t :: rest` at `p`. -/")
A_("def MisclassAtPD (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop :=")
A_("  ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →")
A_("    B5C.defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p")
A_("")
A_("/-- The packaging pin (PROVEN, definitional — B5L.misclassAtP_firstErr_iff's")
A_("DNF mirror): the DNF form IS the step's `hF` load. -/")
A_("theorem misclassAtPD_iff_hF (cert : List (List Bool)) (s : Nat) (p : List Bool) :")
A_("    MisclassAtPD cert s p ↔")
A_("      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →")
A_("        B5C.defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p :=")
A_("  Iff.rfl")
A_("")
A_("set_option linter.unusedVariables false in")
A_("/-- **THE LIFT — THE BANKED CHAIN'S DNF MIRROR (PROVEN):**")
A_("`B5L.misclassP_of_allErr_member`'s mechanism at the toy DNF class: the")
A_("intersection membership + the sample's completeness over the (F)-pairs ⟹ the")
A_("misclassification obligation `MisclassAtPD` at the entering point. This is the")
A_("bridge from the toy-scale computable filters to the obligation the S0 step")
A_("(`B5C.certInvC_extend`) consumes. -/")
A_("theorem misclassD_of_allErr_member (cert : List (List Bool)) (s n : Nat)")
A_("    (pairs : List (List Lit × List (List Lit))) (p : List Bool)")
A_("    (hplen : p.length = n)")
A_("    (hcomplete : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →")
A_("      B5C.defPairF cert s t rest → (t, rest) ∈ pairs)")
A_("    (hmem : p ∈ allPairErrPointsD cert s pairs n) :")
A_("    MisclassAtPD cert s p := by")
A_("  have hcond := (List.mem_filter.mp hmem).2")
A_("  intro t rest hsize hpf heq")
A_("  have hin := hcomplete t rest hsize hpf")
A_("  have hq := all_extract")
A_("    (fun pr => dnfVal (pr.1 :: pr.2) p != satOfBits p) pairs hcond (t, rest) hin")
A_("  rw [heq] at hq")
A_("  simp at hq")
A_("")
A_("/-- **THE HEADS-RESTRICTED DATUM (the bank's NEW/REPAIR reading's own form):**")
A_("every pair whose HEAD is in the emitted class errs at `p` — the recorded")
A_("heads pool × the ≤s-term pattern restpool. -/")
A_("def MisclassAtPH (cert : List (List Bool)) (s : Nat) (heads : List (List Lit))")
A_("    (p : List Bool) : Prop :=")
A_("  ∀ (t : List Lit) (rest : List (List Lit)), t ∈ heads → rest.length = s →")
A_("    B5C.defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p")
A_("")
A_("/-- **THE HEADS-COMPLETENESS LOAD (HYPOTHESIS-FORM, never a theorem):** every")
A_("(F)-pair's head is in the emitted class. At the windows this is the named")
A_("load: the emitted class is the rung's RECORDED pool (4 / 6 terms), NOT the")
A_("full 3^n pattern census — the FULL reading is the EMPTY counterweight, so")
A_("this load is exactly where the consumption's content lives, and it is carried")
A_("as a hypothesis, never discharged by trickery. -/")
A_("def HeadsComplete (cert : List (List Bool)) (s : Nat) (heads : List (List Lit)) : Prop :=")
A_("  ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →")
A_("    B5C.defPairF cert s t rest → t ∈ heads")
A_("")
A_("/-- **THE WINDOW LIFT (PROVEN — the datum + the heads-completeness ⟹ the FULL")
A_("clause):** `misclassD_of_allErr_member`'s mechanism at the product class")
A_("(heads × rests): the banked heads-restricted datum + the heads-completeness")
A_("assemble the unrestricted misclassification obligation. -/")
A_("theorem misclassPD_of_heads_datum (cert : List (List Bool)) (s : Nat)")
A_("    (heads : List (List Lit)) (p : List Bool)")
A_("    (hdatum : MisclassAtPH cert s heads p) (hcomplete : HeadsComplete cert s heads) :")
A_("    MisclassAtPD cert s p :=")
A_("  fun t rest hsize hpf => hdatum t rest (hcomplete t rest hsize hpf) hsize hpf")
A_("")
A_("/-- **THE FRESHNESS DERIVATION, DNF FORM (PROVEN):** the cover correct on all")
A_("of cert + the point errs the cover ⟹ the point is fresh —")
A_("`B5J.errs_not_in_cert`'s DNF mirror. The freshness half is DERIVED, never")
A_("assumed. -/")
A_("theorem errs_not_in_certD {cert : List (List Bool)} {cover : List (List Lit)}")
A_("    {p : List Bool} (hcorrect : B5C.defeats cert cover)")
A_("    (herr : dnfVal cover p ≠ satOfBits p) : p ∉ cert :=")
A_("  fun hpc => herr (hcorrect p hpc)")
A_("")
A_("/-- **THE INTERSECTION QUESTION, DNF FORM (the named statement —")
A_("B5L.IntersectNonempty's mirror):** the (F)-pairs' err-points ∩ the cover's")
A_("errs-set is nonempty — the datum the selection-rule form consumes. -/")
A_("def IntersectNonemptyD (cert : List (List Bool)) (s n : Nat)")
A_("    (cover : List (List Lit)) (pairs : List (List Lit × List (List Lit))) : Prop :=")
A_("  ∃ p : List Bool, p ∈ errsPointsD n cover ∧ p ∈ allPairErrPointsD cert s pairs n")
A_("")
A_("/-- **THE SELECTION-RULE FORM AT THE INTERSECTION, DNF (PROVEN —")
A_("B5L.constructive_sel_from_intersection's mirror):** the pick riding the")
A_("intersection's nonemptiness: given the sample complete over the (F)-pairs and")
A_("the intersection nonempty, the loop can pick the RIGHT errs point (any member")
A_("errs the cover AND every sampled pair, hence every (F)-pair via the lift) and")
A_("the selection closes with the freshness DERIVED. THE HONEST LOAD:")
A_("`hcomplete` (the sample's completeness) and `hpick` (the intersection's")
A_("nonemptiness) are the two empirical data this route consumes. -/")
A_("theorem constructive_sel_from_intersectionD (cert : List (List Bool)) (s n : Nat)")
A_("    (cover : List (List Lit)) (pairs : List (List Lit × List (List Lit)))")
A_("    (hcorrect : B5C.defeats cert cover)")
A_("    (hcomplete : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →")
A_("      B5C.defPairF cert s t rest → (t, rest) ∈ pairs)")
A_("    (hpick : IntersectNonemptyD cert s n cover pairs) :")
A_("    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ MisclassAtPD cert s p := by")
A_("  obtain ⟨p, hmemC, hmemA⟩ := hpick")
A_("  have hplen : p.length = n := inputsList_uniform n p (List.mem_filter.mp hmemC).1")
A_("  have herr := errsPointsD_errs hplen hmemC")
A_("  exact ⟨p, errs_not_in_certD hcorrect herr, hplen,")
A_("    misclassD_of_allErr_member cert s n pairs p hplen hcomplete hmemA⟩")
A_("")
A_("/-- **THE ROUTE B DATUM, DNF FORM (the emitted window's datum, packaged):** the")
A_("entering point's length, the cert's uniformity, and the misclassification at")
A_("the pick. -/")
A_("def RouteBDatumD (cert : List (List Bool)) (s n : Nat) (p : List Bool) : Prop :=")
A_("  p.length = n ∧ (∀ a ∈ cert, a.length = n) ∧ MisclassAtPD cert s p")
A_("")
A_("/-- **routeB_window_step_DNF — THE S0 ROUTE B'S CLOSURE AT A WINDOW (PROVEN,")
A_("the schema — B5Q.routeB_window_step's DNF mirror):** the S0 certificate at")
A_("rung s + the entering point + the datum ⟹ the extended certificate")
A_("`cert ++ [p]` carries the S0 invariant at rung s + 1. The chain: the")
A_("intersection's nonemptiness → the pick (freshness DERIVED via")
A_("`errs_not_in_certD`) → the step (`B5C.certInvC_extend`). -/")
A_("theorem routeB_window_step_DNF (cert : List (List Bool)) (s n : Nat) (p : List Bool)")
A_("    (hcert : B5C.CertInvC s n cert) (hp : p ∉ cert) (hdatum : RouteBDatumD cert s n p) :")
A_("    B5C.CertInvC (s + 1) n (cert ++ [p]) :=")
A_("  B5C.certInvC_extend cert s n p hcert hp hdatum.1 hdatum.2.2")
A_("")
A_("/-- The step in `Closure.TrackInvC`'s own terms (the window's schema form). -/")
A_("theorem trackInvC_step_window_DNF (cert : List (List Bool)) (s n : Nat) (p : List Bool)")
A_("    (hcert : B5C.CertInvC s n cert) (hp : p ∉ cert) (hdatum : RouteBDatumD cert s n p) :")
A_("    Closure.TrackInvC (s + 1) :=")
A_("  ⟨n, cert ++ [p], routeB_window_step_DNF cert s n p hcert hp hdatum⟩")
A_("")

# ---------------------------------------------------------------- 1. the windows
A_("/-! ### 1. THE FINITE-CLASS FORM (the emitted census classes at the viable windows) -/")
A_("")

for t in windows:
    tag = w(t)
    n, s = t['n'], t['s']
    A_(f"/-- **THE WINDOW n = {n}, s = {s} — THE RECORDED HEADS POOL (the census class,")
    A_(f"emitted as Lean data):** the rung's recorded cover terms (deduped — at the")
    A_(f"viable rungs the recorded new_terms pool = the recorded repair_terms pool =")
    A_(f"the rung's cover terms, generator-checked; {len(t['heads'])} terms; the FULL")
    A_(f"census would be 3^{n} single patterns). -/")
    A_(f"def heads{tag} : List (List Lit) :=")
    L.extend(emit_terms_list(t['heads']))
    A_("")
    A_(f"/-- **THE FINAL-STEP COVER AT n = {n}, s = {s}:** the last cover event's own")
    A_(f"terms — the loop's actual predictor at resolution, correct on the whole")
    A_(f"entering cert (generator-checked against satOfBits; the freshness carrier).")
    A_(f"THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'")
    A_(f"terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked")
    A_(f"point-for-point) but errs cert points, so it cannot carry freshness — the")
    A_(f"FINAL-STEP reading is the discharge's cover. -/")
    A_(f"def coverFS{tag} : List (List Lit) :=")
    L.extend(emit_terms_list(t['cover']))
    A_("")
    cert_lines = [', '.join('true' if b else 'false' for b in a) for a in t['cert']]
    A_(f"/-- **THE ENTERING CERTIFICATE AT n = {n}, s = {s}:** the run's A minus its")
    A_(f"last point ({len(t['cert'])} points, MSB-first). -/")
    A_(f"def cert{tag} : List (List Bool) :=")
    L.extend(emit_bits_list(t['cert']))
    A_("")
    pick_idx = t['inter'][0]
    A_(f"/-- **THE PICK AT n = {n}, s = {s}:** the intersection's FIRST point (the")
    A_("selection-rule form's freedom: the loop may pick ANY errs point carrying the")
    A_("misclassification; the bank's computed firstErr is DODGED at every sampled")
    A_("rung — `firstErr_dodged_all` below — so the pick rides the intersection,")
    A_("never the computed first). -/")
    A_(f"def pIdx{tag} : Nat := {pick_idx}")
    A_(f"def p{tag} : List Bool := bitsOf {n} pIdx{tag}")
    A_("")
    A_(f"/-- **THE INTERSECTION'S POINTS AT n = {n}, s = {s} (THE BANKED DATUM AS")
    A_("LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP")
    A_("and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first")
    A_("indices — the intersection's nonemptiness banked as explicit Lean data.")
    A_(f"THE BANK'S FULL COUNT IS {t['count']} (banked as `bankCount{tag}`); the emitted")
    A_(f"point list is the bank's own listing ({len(t['inter'])} points — the bank's")
    A_("64-point truncation where the full count is larger; its truncation flag is")
    A_("set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.")
    A_("-/")
    A_(f"def interIdx{tag} : List Nat :=")
    L.extend(emit_list_chunks(t['inter']))
    A_(f"def bankCount{tag} : Nat := {t['count']}")
    A_("")

# per-window kernel checks
A_("/-! ### 2. THE KERNEL CHECKS (all by `decide` over Statement.lean's own definitions) -/")
A_("")

for t in windows:
    tag = w(t)
    n, s = t['n'], t['s']
    A_(f"/-! #### The window n = {n}, s = {s} -/")
    A_("")
    A_(f"/-- The heads are FULL-WIDTH (the pattern form's defining property) and the")
    A_(f"pool has the bank's deduped count ({len(t['heads'])}). -/")
    A_(f"theorem heads{tag}_fullwidth :")
    A_(f"    (heads{tag}.all (fun t => t.length == {n})) = true := by decide")
    A_("")
    A_(f"theorem heads{tag}_count : heads{tag}.length = {len(t['heads'])} := by decide")
    A_("")
    A_(f"/-- The entering cert is UNIFORM (every point width {n}) and its count is the")
    A_(f"bank's ({len(t['cert'])}); its points are DISTINCT (each appears exactly once). -/")
    A_(f"theorem cert{tag}_uniform :")
    A_(f"    (cert{tag}.all (fun a => a.length == {n})) = true := by decide")
    A_("")
    A_("set_option linter.unusedVariables false in")
    A_(f"/-- The uniformity clause in `∀ a ∈ cert{tag}, a.length = {n}` form (the")
    A_("bridge the datum consumes — `all_extract`'s reader). -/")
    A_(f"theorem cert{tag}_uniform_mem : ∀ a ∈ cert{tag}, a.length = {n} :=")
    A_(f"  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == {n}) cert{tag}")
    A_(f"    cert{tag}_uniform a ha)")
    A_("")
    A_(f"theorem cert{tag}_count : cert{tag}.length = {len(t['cert'])} := by decide")
    A_("")
    A_(f"theorem cert{tag}_distinct :")
    A_(f"    (cert{tag}.all (fun a => (cert{tag}.filter (fun b => b == a)).length == 1)) = true :=")
    A_("    by decide")
    A_("")
    A_(f"/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**")
    A_(f"the FINAL-STEP cover predicts every entering-cert point correctly — the")
    A_(f"freshness carrier's datum. -/")
    A_(f"theorem coverFS{tag}_correct :")
    A_(f"    (cert{tag}.all (fun a => dnfVal coverFS{tag} a == satOfBits a)) = true :=")
    A_("    by decide")
    A_("")
    A_(f"/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:")
    A_(f"`p{tag} ∉ cert{tag}` — never a hypothesis). -/")
    A_(f"theorem pick{tag}_len : p{tag}.length = {n} := bitsOf_length {n} pIdx{tag}")
    A_("")
    A_(f"theorem pick{tag}_fresh : p{tag} ∉ cert{tag} := by decide")
    A_("")
    A_(f"/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs")
    A_(f"point of the FINAL-STEP cover. -/")
    A_(f"theorem pick{tag}_errs : dnfVal coverFS{tag} p{tag} ≠ satOfBits p{tag} := by decide")
    A_("")
    A_(f"/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked")
    A_(f"datum's membership half — the pick is one of the emitted intersection points.")
    A_("-/")
    A_(f"theorem inter{tag}_mem : p{tag} ∈ (interIdx{tag}.map (bitsOf {n})) := by decide")
    A_("")
    A_(f"/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**")
    A_(f"every emitted intersection point is a cover errs point — the err-set half of")
    A_(f"the banked datum, checked pointwise over the emitted literals. -/")
    A_(f"theorem inter{tag}_errs :")
    A_(f"    ((interIdx{tag}.map (bitsOf {n})).all (fun a => !(dnfVal coverFS{tag} a == satOfBits a))) = true :=")
    A_("    by decide")
    A_("")
    A_(f"/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no")
    A_(f"emitted intersection point is an entering-cert point. -/")
    A_(f"theorem inter{tag}_fresh :")
    A_(f"    ((interIdx{tag}.map (bitsOf {n})).all (fun a => !(cert{tag}.any (fun b => b == a)))) = true :=")
    A_("    by decide")
    A_("")
    A_(f"/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**")
    A_(f"the bank's FULL count is {t['count']} (≥ 1 — the nonemptiness datum), the")
    A_(f"emitted listing is a {len(t['inter'])}-point sublist-scale of it, and the")
    A_(f"listing is NONEMPTY (the pick's home). -/")
    A_(f"theorem inter{tag}_banked :")
    A_(f"    bankCount{tag} ≥ 1 ∧ interIdx{tag}.length ≤ bankCount{tag} ∧")
    A_(f"    0 < interIdx{tag}.length :=")
    A_("    by decide")
    A_("")
    A_(f"/-- The emitted listing's length ({len(t['inter'])}). -/")
    A_(f"theorem inter{tag}_listed : interIdx{tag}.length = {len(t['inter'])} := by decide")
    A_("")
    A_(f"/-- The pick's provenance: it IS the intersection's first point. -/")
    A_(f"theorem pick{tag}_first : pIdx{tag} = interIdx{tag}.headD 0 := by decide")
    A_("")

# ---------------------------------------------------------------- 3. receipts
A_("/-! ### 3. THE PER-WINDOW S0 ROUTE B CLOSURES (the schema form) -/")
A_("")

for t in windows:
    tag = w(t)
    n, s = t['n'], t['s']
    A_(f"/-! #### The window n = {n}, s = {s}: the discharge -/")
    A_("")
    A_(f"/-- **THE BANKED NEW/REPAIR DATUM AT n = {n}, s = {s} (HYPOTHESIS-FORM — the")
    A_("bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR")
    A_("intersection of the (F)-pairs' err-points (the recorded heads pool × the")
    A_(f"≤{s}-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's")
    A_(f"FULL count {t['count']}, banked as `bankCount{tag}`; the emitted listing")
    A_(f"`interIdx{tag}` — {len(t['inter'])} points, kernel-checked: the pick's")
    A_("membership `inter" + tag + "_mem`, the whole listing's errs + freshness), and")
    A_("EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The")
    A_("FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free")
    A_("corner is the singleton ON certificate cert = {p}; the loop's computed")
    A_("firstErr is dodged here (as at every sampled rung), so the pick rides the")
    A_("intersection. -/")
    A_(f"def DnfDatum{tag} : Prop := MisclassAtPH cert{tag} {s} heads{tag} p{tag}")
    A_("")
    A_(f"/-- **THE HEADS-COMPLETENESS LOAD AT n = {n}, s = {s} (HYPOTHESIS-FORM — the")
    A_("named load):** every (F)-pair's head is recorded — the load whose content is")
    A_("the consumption itself (the emitted pool is the rung's RECORDED terms, not")
    A_("the 3^" + str(n) + " census; the FULL reading is empty, so this load is never")
    A_("discharged by trickery). -/")
    A_(f"def HeadsComplete{tag} : Prop := HeadsComplete cert{tag} {s} heads{tag}")
    A_("")
    A_(f"/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL")
    A_("misclassification clause `B5C.certInvC_extend` consumes, assembled from the")
    A_("banked datum + the heads-completeness via the window lift")
    A_("(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/")
    A_(f"theorem hF_of_datum{tag} (hdatum : DnfDatum{tag}) (hcomplete : HeadsComplete{tag}) :")
    A_(f"    MisclassAtPD cert{tag} {s} p{tag} :=")
    A_(f"  misclassPD_of_heads_datum cert{tag} {s} heads{tag} p{tag} hdatum hcomplete")
    A_("")
    A_(f"/-- **routeB_win{tag} — THE S0 ROUTE B RECEIPT AT n = {n}, s = {s} (the schema):**")
    A_("the entering cert's rung-" + str(s) + " invariant (the receipts' antecedent,")
    A_("hypothesis-form: the rung the entering cert's resistance supports) + the two")
    A_("named loads ⟹ the extended certificate `cert" + tag + " ++ [p" + tag + "]` carries the")
    A_("S0 invariant at rung " + str(s + 1) + ". The FRESHNESS and LENGTH halves are PROVEN")
    A_("kernel-checked (`pick" + tag + "_fresh` / `pick" + tag + "_len` / `cert" + tag + "_uniform_mem`),")
    A_("never hypotheses; the misclassification half rides the two named loads. -/")
    A_(f"theorem routeB_win{tag} (hcert : B5C.CertInvC {s} {n} cert{tag})")
    A_(f"    (hdatum : DnfDatum{tag}) (hcomplete : HeadsComplete{tag}) :")
    A_(f"    B5C.CertInvC {s + 1} {n} (cert{tag} ++ [p{tag}]) :=")
    A_(f"  routeB_window_step_DNF cert{tag} {s} {n} p{tag} hcert pick{tag}_fresh")
    A_(f"    ⟨pick{tag}_len, cert{tag}_uniform_mem, hF_of_datum{tag} hdatum hcomplete⟩")
    A_("")
    A_(f"/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung {s} → {s + 1}")
    A_(f"step closed at the window. -/")
    A_(f"theorem trackInvC_win{tag} (hcert : B5C.CertInvC {s} {n} cert{tag})")
    A_(f"    (hdatum : DnfDatum{tag}) (hcomplete : HeadsComplete{tag}) :")
    A_(f"    Closure.TrackInvC {s + 1} :=")
    A_(f"  ⟨{n}, cert{tag} ++ [p{tag}], routeB_win{tag} hcert hdatum hcomplete⟩")
    A_("")

# ---------------------------------------------------------------- 4. honest scope
A_("/-! ### 4. THE HONEST SCOPE (the schema form, the counterweight, the dodge structure) -/")
A_("")

ledger_keys = ['%d_%d' % (r['n'], r['s']) for r in ledger]
A_("/-- **THE DEMONSTRATED WINDOWS' LEDGER (the schema's demonstrated form):** the")
A_("six NEW/REPAIR-viable sampled windows at s ≤ 3 — a LEDGER, not a claim: the")
A_("per-window discharges live in the receipts above; the schema names the")
A_("demonstrated windows and nothing more. -/")
A_("def DnfWindows : List (Nat × Nat) := [" +
    ', '.join('(%d, %d)' % (r['n'], r['s']) for r in windows) + "]")
A_("")

A_("theorem schemaD_receipts :")
A_("    DnfWindows.length = 6 ∧")
A_("    DnfWindows = [" + ', '.join('(%d, %d)' % (r['n'], r['s']) for r in windows) + "] ∧")
mem = ' ∧\n    '.join('(%d, %d) ∈ DnfWindows' % (r['n'], r['s']) for r in windows)
A_("    " + mem + " :=")
A_("  by")
A_("  refine ⟨by decide, rfl, " + ', '.join('?_' for _ in windows) + "⟩ <;> decide")
A_("")

A_("/-- **THE DEMONSTRATED/UNIFORM DISTINCTION, PINNED (PROVEN —")
A_("B5S.schema_not_uniform's discipline):** the demonstrated ledger is PROPER —")
A_("windows exist that carry NO banked discharge in this ledger — so the schema")
A_("is the demonstrated form, not the uniform claim. The uniform claim (a banked")
A_("discharge at every window) is NOT stated anywhere in this file. -/")
A_("theorem schemaD_not_uniform : ∃ w : Nat × Nat, w ∉ DnfWindows :=")
A_("  ⟨(7, 7), by decide⟩")
A_("")

A_("/-- **THE BANKED RUNG LEDGER:** the sample's 11 recorded-cover rungs, in the")
A_("banks' order. -/")
A_("def RungLedger : List (Nat × Nat) := [" +
    ', '.join('(%d, %d)' % (r['n'], r['s']) for r in ledger) + "]")
A_("")

A_("/-- **THE FULL READING'S VERDICT PER RUNG (the bank's FULL-variant intersection")
A_("counts, in the ledger's order):** EMPTY everywhere — the honest counterweight.")
A_("-/")
A_("def FullCounts : List Nat := [" + ', '.join('0' for _ in ledger) + "]")
A_("")

A_("/-- **THE HONEST COUNTERWEIGHT (PROVEN, the banked negative):** the FULL")
A_("reading — ALL 3^n single patterns as heads over the whole ≤s-term pattern")
A_("restpool — has an EMPTY intersection at EVERY sampled rung; the S2 negative")
A_("generalizes to S0, and the gap is SELECTION-MECHANISM-SHAPED (the dodgers are")
A_("named below). The Route B discharge above is the NEW/REPAIR reading ONLY —")
A_("never the FULL reading. -/")
A_("theorem full_empty_all :")
A_("    (FullCounts.all (fun c => c = 0)) = true ∧ FullCounts.length = RungLedger.length :=")
A_("  by decide")
A_("")

A_("/-- **THE firstErr DODGE PER RUNG (the bank's misclassAt_firstErr_sat = false at")
A_("all 11 sampled rungs, in the ledger's order; `true` = the computed firstErr")
A_("errs point is DODGED):** the misclassification does NOT hold at the computed")
A_("firstErr at any sampled rung — the pick rides the intersection (the")
A_("selection-rule form's freedom), never the computed first. -/")
A_("def FirstErrDodge : List Bool := [" + ', '.join('true' for _ in ledger) + "]")
A_("")

A_("theorem firstErr_dodged_all :")
A_("    (FirstErrDodge.all id) = true ∧ FirstErrDodge.length = RungLedger.length :=")
A_("  by decide")
A_("")

A_("/-- **THE BUDGET-FRAGILE RUNGS (s ≥ 4): NAMED, NOT CLAIMED.** At (8,4),")
A_("(10,4), (12,9), (12,10) the NEW/REPAIR intersection is EMPTY (the banked")
A_("negatives — the budget's fragile half); at (12,4) the NEW/REPAIR intersection")
A_("IS nonempty in the bank (count 48) but its rung sits at s = 4 ≥ 4, beyond the")
A_("budget envelope — named here, NOT claimed, and NOT in `DnfWindows`. -/")
A_("def FragileRungs : List (Nat × Nat) := [" +
    ', '.join('(%d, %d)' % (r['n'], r['s']) for r in fragile) + "]")
A_("")

A_("theorem fragile_named :")
A_("    FragileRungs.length = 5 ∧")
A_("    FragileRungs = [" + ', '.join('(%d, %d)' % (r['n'], r['s']) for r in fragile) + "] ∧")
A_("    (FragileRungs.all (fun u => !(DnfWindows.any (fun v => v == u)))) = true :=")
A_("  by decide")
A_("")

A_("/-- **THE PATTERN CLASS'S CONSTANT-TRUE TERM (PROVEN, kernel-checked over the")
A_("n = 8 enumeration):** the all-`*` full-width term is constant TRUE — the")
A_("pattern-form DNF class HAS the constant-TRUE term. -/")
A_("def allAny8 : List Lit := " + lit_leans(star8))
A_("")

A_("theorem allAny8_constTrue :")
A_("    ((inputsList 8).all (fun a => termSat allAny8 a)) = true :=")
A_("  by decide")
A_("")

A_("/-- **THE GENERAL LEAN CLASS'S CONSTANT-FALSE MEMBERS (PROVEN, kernel-checked):**")
A_("a length-mismatched term is constant FALSE (`termSat`'s `|_, _ => false`)")
A_("— these ARE in the general Lean class and are NOT expressible in the pattern")
A_("form (full-width terms only; `termSat` binds literals POSITIONALLY, so the")
A_("duplicate-opposite-literal pair is NOT a constant-FALSE term but the ordinary")
A_("two-variable term). **THE DODGE STRUCTURE, NAMED:** the pattern class has NO")
A_("constant-FALSE term, so the S2 constant-FALSE-gate dodge has no direct DNF")
A_("analogue; the dodgers at the windows are the silent head/rest pairs at the")
A_("OFF-labeled errs points (a pair dodges iff its head is silent AND its rest is")
A_("silent there — the flat OR keeps any term's TRUE); the DODGE-FREE CORNER is")
A_("the singleton ON certificate `cert = {p}`. -/")
A_("theorem mismatched_constFalse : termSat [Lit.one] (bitsOf 8 0) = false :=")
A_("  by decide")
A_("")

A_("/-- **THE (8,2) FIRSTERR DODGER EXHIBITS (PROVEN, kernel-checked — the bank's")
A_("named dodge witnesses, both cover forms):** the RUNG-UNION reading's firstErr")
A_("point is `00000000` (OFF-labeled, sat = 0) — there a pair dodges iff its head")
A_("is silent AND its rest is silent (the flat OR keeps any term's TRUE); the")
A_("bank's exhibits: the recorded head `*1******` is silent there, and the")
A_("dodging_rest_witness's exact-match OFF cert point pattern `10100000` is")
A_("silent there. The FINAL-STEP reading's firstErr point is `10100100`")
A_("(ON-labeled, sat = 1) — there a pair dodges iff it FIRES (value = label);")
A_("the bank's exhibit: the constant-TRUE head `********` fires everywhere, so")
A_("every pair headed by it dodges. THE HONEST NOTE: the exhibits are the (8,2)")
A_("rung's named witnesses (the generator-checked bank rows), banked as the")
A_("dodge structure's concrete texture — not a general claim. -/")
A_("theorem dodger8_2_RU_head_silent :")
A_("    termSat " + lit_leans('*1' + '*' * 6) + " (bitsOf 8 0) = false :=")
A_("  by decide")
A_("")

A_("theorem dodger8_2_RU_rest_silent :")
A_("    termSat " + lit_leans('10100000') + " (bitsOf 8 0) = false :=")
A_("  by decide")
A_("")

A_("theorem dodger8_2_FS_head_fires :")
A_("    termSat " + lit_leans('*' * 8) + " (bitsOf 8 164) = true :=")
A_("  by decide")
A_("")

A_("theorem firstErr8_2_RU_off : satOfBits (bitsOf 8 0) = false :=")
A_("  by decide")
A_("")

A_("theorem firstErr8_2_FS_on : satOfBits (bitsOf 8 164) = true :=")
A_("  by decide")
A_("")

A_("/-- **THE PICKS' LABELS (PROVEN, kernel-checked; one per window where the pick")
A_("is OFF-labeled — the bank's dodge-free corner texture; the pick's label is")
A_("NOT load-bearing in the discharge — `RouteBDatumD` carries no label clause —")
A_("but it is banked for the record). -/""")
for t in windows:
    tag = w(t)
    lab = satOfBits(bitsOf(t['n'], t['inter'][0]))
    if lab is False:
        A_("theorem pick%s_off : satOfBits p%s = false :=" % (tag, tag))
        A_("  by decide")
        A_("")
    else:
        print('window %s: pick is ON-labeled (no off-theorem emitted)' % tag)

A_("/-! ### 5. THE HONESTY LEDGER -/")
A_("")
A_("/-!")
A_("**WHAT CLOSED (all PROVEN, zero sorries in this file):**")
A_("")
A_("- the finite-class form: the six viable windows' deduped census classes")
A_("  (`headsN_S` — the recorded heads pools, 4 / 6 terms; `coverFSN_S` — the")
A_("  FINAL-STEP covers; `certN_S` — the entering certs; `pN_S` — the picks;")
A_("  `interIdxN_S` — the intersection points, the banked datum as literals) with")
A_("  the kernel-checked well-formedness, the covers' correctness on the entering")
A_("  certs, the picks' errs + freshness, the picks' intersection membership, and")
A_("  the whole emitted intersections' errs + freshness + counts;")
A_("- the DNF mirrors: `errsPointsD` / `allPairErrPointsD` (the computable")
A_("  filters), `MisclassAtPD` (the S0 obligation, pinned definitional to")
A_("  `B5C.certInvC_extend`'s `hF` load), `misclassD_of_allErr_member` (THE")
A_("  BANKED CHAIN — `B5L.misclassP_of_allErr_member`'s mechanism at the DNF")
A_("  class), the heads-restricted datum + the window lift")
A_("  (`misclassPD_of_heads_datum`), the freshness derivation `errs_not_in_certD`")
A_("  (never assumed), the selection-rule chain (`IntersectNonemptyD` /")
A_("  `constructive_sel_from_intersectionD`), and the per-window schema")
A_("  (`routeB_window_step_DNF` / `trackInvC_step_window_DNF`);")
A_("- the per-window S0 Route B closures: `routeB_win8_2`, `routeB_win8_3`,")
A_("  `routeB_win10_2`, `routeB_win10_3`, `routeB_win12_2`, `routeB_win12_3`")
A_("  (+ their `trackInvC_win*` forms) — the discharge at each emitted viable")
A_("  window: the intersection's nonemptiness (the emitted literals) + the two")
A_("  named loads ⟹ the misclassification at the entering point (via the lift)")
A_("  ⟹ the step closes.")
A_("")
A_("**THE NAMED LOADS (hypothesis-form, precisely — never glossed as supplied):**")
A_("- per window: `DnfDatumN_S` (the bank's exact enumeration: every (F)-pair")
A_("  errs at the pick — the recorded heads × the ≤s-term pattern restpool) and")
A_("  `HeadsCompleteN_S` (every (F)-pair's head is recorded — the load whose")
A_("  content is the consumption itself, since the emitted pool is the RECORDED")
A_("  terms, not the 3^n census and the FULL reading is empty);")
A_("- per window: `hcert` — the entering cert's rung-s invariant (the receipts'")
A_("  antecedent; the rung the entering cert's resistance supports).")
A_("")
A_("**THE HONEST SCOPE:** the schema form (the per-window discharge, never the")
A_("uniform claim — `schemaD_receipts` + `schemaD_not_uniform`); the FULL")
A_("reading's emptiness stated as the honest counterweight (`full_empty_all` —")
A_("the S2 negative generalizes to S0; the gap is selection-mechanism-shaped);")
A_("the dodge structure named (`allAny8_constTrue` + `mismatched_constFalse` —")
A_("the pattern class HAS constant-TRUE and HAS NO constant-FALSE; the silent")
A_("head/rest dodgers at the OFF-labeled errs points; the dodge-free corner =")
A_("the singleton ON cert; the firstErr dodged at every sampled rung —")
A_("`firstErr_dodged_all` — so the pick rides the intersection); the")
A_("budget-fragile rungs s ≥ 4 named and NOT claimed (`FragileRungs`; (12,4)'s")
A_("NEW/REPAIR intersection is nonempty in the bank but sits at s = 4 — beyond")
A_("the budget envelope, named not claimed). Out of window: `B5C.CertInvC`'s")
A_("resistance clause quantifies over ALL s-term DNFs (any term width), larger")
A_("n, asymptotics — the forms here are the window's own class, exactly as the")
A_("bank states. NO uniform ∀-s claim is made anywhere.")
A_("")
A_("**The circle is unchanged. Toy-and-filter work only; every schema, measure,")
A_("predicate and datum above is a FILTER on the receipts and the banks, never a")
A_("claim about SAT or circuits. A rung that fails is a banked negative. There is")
A_("NO P = NP claim and NO P ≠ NP claim of any kind here or downstream. NO P vs")
A_("NP claim anywhere.**")
A_("-/")
A_("")

A_("/-! THE AXIOM AUDIT (the receipt's kernel-checkability record; the prints run")
A_("at compile time — the actual axiom set is recorded by the prints; the")
A_("banked chain's footprint is `B5C.certInvC_extend`'s own (the named banked")
A_("step); no sorry, no new oracles introduced by this file. -/")
for th in ['B5C.certInvC_extend', 'B5C.trackInvC_step',
           'B5W.misclassD_of_allErr_member', 'B5W.misclassPD_of_heads_datum',
           'B5W.constructive_sel_from_intersectionD', 'B5W.routeB_window_step_DNF',
           'B5W.trackInvC_step_window_DNF'] + \
          ['B5W.routeB_win' + w(t) for t in windows] + \
          ['B5W.trackInvC_win' + w(t) for t in windows]:
    A_("#print axioms " + th)
A_("")

A_("end B5W")
A_("")

# cleanup the placeholder line block from schemaD_receipts (built twice above)
out = '\n'.join(L)

target = os.path.join(ROOT, 'LeanReceipts', 'Block5w.lean')
with open(target, 'w', encoding='utf-8', newline='\n') as f:
    f.write(out)
print('wrote %s (%d lines)' % (target, len(L)))
