#!/usr/bin/env python3
"""gen_block5z.py — THE S0 ROUTE B'S LOAD DISCHARGE AT THE SIX DNF WINDOWS.

Block5w named three hypothesis-form loads per window: hcert (the entering
cert's rung-s invariant), DnfDatumN_S (every (F)-pair errs at the pick) and
HeadsCompleteN_S (every (F)-pair's head is recorded). This generator emits
LeanReceipts/LeanReceipts/Block5z.lean — an INDEPENDENT file touching nothing
existing — which:

1. DISCHARGES DnfDatumN_S at all six windows: every recorded head FIRES at
   the OFF-labeled pick (kernel-checked per window), so every pair errs at
   the pick regardless of its rest — the class-exact reason the bank's
   intersection datum holds at the pick (the pick is the bank's first
   intersection point, banked in Block5w as pickN_S_first);
2. BANKS THE NEGATIVES, kernel-checked: hcert-as-named (CertInvC s n
   certN_S) is REFUTABLE at every window — Block5w's own FINAL-STEP cover
   (an s-term DNF, generator-checked correct on certN_S) is the witness;
   HeadsCompleteN_S is REFUTABLE at every window — an explicit (F)-pair
   with an unrecorded head is the witness; and at the s = 3 windows even
   the UNRESTRICTED datum MisclassAtPD certN_S s pN_S is refutable (the
   X/Y/Z dodger quadruple);
3. UPGRADES THE STEP UNCONDITIONALLY at all six windows — the honest form
   the bank's own data certifies: the run's FULL A-set (certN_S ++ tip)
   carries the rung-s invariant (kernel-checked via the spread datum: no
   pattern fires on >= 2 ON points of A without firing on some OFF point —
   the counting pigeonhole then gives resistance at rung s since |ON| = s+1
   > s), and the pick pN_S misclassifies EVERY (F)-pair against the FULL A
   (kernel-checked via the key datum at the ON anchor a0 = the 100..0
   point). So
     trackInvC_winN_S_uncond : Closure.TrackInvC (s + 1)
   closes with NO hypothesis-form loads remaining, consuming the discharged
   datum mechanism + Block5w's proven mirrors (routeB_window_step_DNF).
4. The (F)-pair listings: the exact defPairF-pair counts are
   generator-re-derived by inclusion-exclusion (no truncation — the counts
   are banked as literals with the 5000-line honesty note); the full
   listings exceed any inline emission, so the datum is discharged in the
   compact checked form (count + spot exhibits + provenance).

The generator RE-DERIVES every banked fact from the two banks
(record/data/dnf_intersection.json + d_checker_results.json) with its own
reimplementation of Statement.lean's toy semantics (parseLenF/evalF/satF/
termSat/dnfVal/bitsOf) and EXITS 1 on any mismatch. Zero new enumeration
beyond the banks' recorded listings and the toy-scale pattern censuses the
banks already ran. NO P vs NP claim anywhere.

Usage: gen_block5z.py [k] — emit machinery + the first k windows only
(the early-write discipline: emit + compile per section); default: all six.
"""
import json, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DATA = os.path.join(ROOT, 'record', 'data')
OUT = os.path.join(ROOT, 'LeanReceipts', 'LeanReceipts', 'Block5z.lean')

# ------------------------------------------------------------------ semantics
def parseLenF(bits):
    if not bits: return None
    b0 = bits[0]
    if b0 == False:
        if len(bits) >= 2 and bits[1] == False: return ('F', 2)
        if len(bits) >= 3 and bits[1] == True and bits[2] == False: return ('V', 3)
        if len(bits) >= 3 and bits[1] == True and bits[2] == True: return ('B', 3)
        return None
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

def bits_of_str(s):
    return [c == '1' for c in s]

def satOfBits(s):
    b = bits_of_str(s) if isinstance(s, str) else list(s)
    r = parseLenF(b)
    if r is None: return False
    return satF(r[0])

def termSat(t, a):
    if isinstance(t, str):
        a = bits_of_str(a) if isinstance(a, str) else list(a)
        if len(t) == 0: return len(a) == 0
        if len(a) == 0: return False
        l, b = t[0], a[0]
        if l == '0': sat = (b == False)
        elif l == '1': sat = (b == True)
        elif l == '*': sat = True
        else: raise AssertionError('bad pattern char ' + l)
        if not sat: return False
        return termSat(t[1:], a[1:])
    if len(t) == 0: return len(a) == 0
    if len(a) == 0: return False
    l, b = t[0], a[0]
    sat = (b == False) if l == 0 else (b == True) if l == 1 else True
    return sat and termSat(t[1:], a[1:])

def dnfVal(terms, a):
    return any(termSat(t, a) for t in terms)

def bitsOf(w, k):
    return ''.join('1' if (k // 2 ** (w - 1 - i)) % 2 == 1 else '0' for i in range(w))

def lit_leans(t):
    return '[' + ', '.join('Lit.zero' if c == '0' else 'Lit.one' if c == '1' else 'Lit.any'
                           for c in t) + ']'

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

def die(msg):
    print('GEN-BLOCK5Z MISMATCH: ' + msg, file=sys.stderr)
    sys.exit(1)

# ------------------------------------------------------------------ the banks
di = json.load(open(os.path.join(DATA, 'dnf_intersection.json')))
dc = json.load(open(os.path.join(DATA, 'd_checker_results.json')))

runs = {}
for ri, rc in zip(di['runs'], dc['runs']):
    runs[(ri['n'], ri['s'])] = (ri, rc)

WINDOWS = [(8, 2), (8, 3), (10, 2), (10, 3), (12, 2), (12, 3)]

# Block5w's emitted literals (cross-checked against the banks)
EMIT_CERT = {
 (8, 2):  ['01000000', '00000000', '10000000', '10100000'],
 (8, 3):  ['01000000', '00000000', '10000000', '10100000', '10100100', '00000100'],
 (10, 2): ['0100000000', '0000000000', '1000000000', '1010000000'],
 (10, 3): ['0100000000', '0000000000', '1000000000', '1010000000', '1010010000', '0000010000'],
 (12, 2): ['010000000000', '000000000000', '100000000000', '101000000000'],
 (12, 3): ['010000000000', '000000000000', '100000000000', '101000000000',
           '101001000000', '000001000000'],
}
EMIT_PICK = {(8, 2): 192, (8, 3): 196, (10, 2): 768, (10, 3): 784, (12, 2): 3072, (12, 3): 3136}

def bank_record(ri, rc):
    newd, repd = [], []
    for e in rc['cover_events']:
        for t in e['new_terms']:
            if t not in newd: newd.append(t)
        for t in e['repair_terms']:
            if t not in repd: repd.append(t)
    if newd != repd:
        die(f"run (n={ri['n']},s={ri['s']}): NEW heads != REPAIR heads")
    return dict(A=ri['reconstruction']['A'], FS=ri['FINAL-STEP']['terms_sample'],
                heads=newd, inter=ri['FINAL-STEP']['variant_NEW']['intersection']['points'],
                count=ri['FINAL-STEP']['variant_NEW']['intersection']['count'])

def patterns(n):
    """All 3^n full-width patterns as (fixedmask, vals) int pairs."""
    for mask in range(3 ** n):
        fm, fv, m = 0, 0, mask
        for i in range(n):
            d = m % 3
            bit = n - 1 - i
            if d == 1: fv |= (1 << bit); fm |= (1 << bit)
            elif d == 2: fm |= (1 << bit)
            m //= 3
        yield fm, fv

def fires(fm, fv, pt):
    return (fv & ~pt & fm) == 0

def pair_count(heads, cert, s, n):
    """Exact count of defPairF pairs (t, rest): t in heads, rest an ordered
    s-tuple of full-width patterns, t :: rest defeats cert. Inclusion-
    exclusion over the ON points the rest must cover."""
    lab = [satOfBits(a) for a in cert]
    offsI = [int(cert[i], 2) for i in range(len(cert)) if not lab[i]]
    onsI = [int(cert[i], 2) for i in range(len(cert)) if lab[i]]
    pool = [(fm, fv) for fm, fv in patterns(n)
            if all(not fires(fm, fv, o) for o in offsI)]
    total = 0
    for t in heads:
        if not all(termSat(t, a) is False for a in cert if not satOfBits(a)):
            continue
        unc = [o for o in onsI if not termSat(t, ''.join(
            '1' if (o >> (n - 1 - i)) & 1 else '0' for i in range(n)))]
        m = len(unc)
        cnt = 0
        for V in range(1 << m):
            avoid = len([1 for fmv in pool
                         if not any(fires(fmv[0], fmv[1], unc[j])
                                    for j in range(m) if (V >> j) & 1)])
            cnt += (-1) ** bin(V).count('1') * (avoid ** s)
        total += cnt
    return total, len(pool)

def defeats_cert(t, rest, cert):
    return all(dnfVal([t] + rest, a) == satOfBits(a) for a in cert)

# ------------------------------------------------------------------ derive
recs = {}
for (n, s) in WINDOWS:
    ri, rc = runs[(n, s)]
    rec = bank_record(ri, rc)
    A = rec['A']
    cert = A[:-1]
    tag = '%d_%d' % (n, s)
    if cert != EMIT_CERT[(n, s)]:
        die(f'({tag}) bank cert != Block5w emitted cert')
    heads = rec['heads']
    cov = rec['FS']
    pick_idx = int(rec['inter'][0], 2)
    if pick_idx != EMIT_PICK[(n, s)]:
        die(f'({tag}) bank pick != Block5w emitted pick')
    if len(cov) != s:
        die(f'({tag}) FS cover term count != s')
    for a in cert:
        if dnfVal(cov, a) != satOfBits(a):
            die(f'({tag}) FS cover not correct on {a}')
    p = bitsOf(n, pick_idx)
    lab = [satOfBits(a) for a in A]
    ons = [A[i] for i in range(len(A)) if lab[i]]
    offs = [A[i] for i in range(len(A)) if not lab[i]]
    tip = A[-1]
    a0 = '1' + '0' * (n - 1)
    if a0 not in ons:
        die(f'({tag}) the 100..0 ON anchor not in ons')
    onsI = [int(x, 2) for x in ons]
    offsI = [int(x, 2) for x in offs]
    pI = int(p, 2)
    # the spread datum: no pattern fires on >= 2 ON points of A without
    # firing on some OFF point of A
    for fm, fv in patterns(n):
        cnt = sum(1 for o in onsI if fires(fm, fv, o))
        if cnt >= 2 and not any(fires(fm, fv, o) for o in offsI):
            die(f'({tag}) spread violation')
    # the key datum: no pattern fires on a0 while silent on all OFF(A) and at p
    for fm, fv in patterns(n):
        if fires(fm, fv, int(a0, 2)) and not any(fires(fm, fv, q) for q in offsI) \
                and not fires(fm, fv, pI):
            die(f'({tag}) key violation')
    if p in A:
        die(f'({tag}) pick not fresh vs A')
    if satOfBits(p) is not False:
        die(f'({tag}) pick not OFF-labeled')
    if not all(termSat(t, p) for t in heads):
        die(f'({tag}) not every recorded head fires at the pick')
    # the HeadsComplete refutation pair
    if s == 2:
        hc_t = '1*00' + '*' * (n - 4)
        hc_r = ['*1' + '*' * (n - 2)] * s
    else:
        hc_t = '1***1' + '*' * (n - 5)
        hc_r = ['*1' + '*' * (n - 2), '1*0' + '*' * (n - 3), '10***1' + '*' * (n - 6)]
    if hc_t in heads:
        die(f'({tag}) HC refutation head is recorded')
    if not defeats_cert(hc_t, hc_r, cert):
        die(f'({tag}) HC refutation pair does not defeat cert')
    # the s=3 unrestricted-datum-vs-cert falsifier (the X/Y/Z dodger)
    xyz = None
    if s == 3:
        X = '01' + '*' * (n - 2)
        Y = '1*0**0' + '*' * (n - 6)
        Z = '10***1' + '*' * (n - 6)
        if not defeats_cert(X, [Y, Z, Y], cert):
            die(f'({tag}) XYZ dodger does not defeat cert')
        if dnfVal([X, Y, Z, Y], p) is not False:
            die(f'({tag}) XYZ dodger not silent at the pick')
        xyz = (X, Y, Z)
    # the two spot exhibits (defPairF pairs erring at the pick)
    if s == 2:
        exs = [('1*0' + '*' * (n - 3), ['*1' + '*' * (n - 2)] * 2),
               ('*1' + '*' * (n - 2), ['1*0' + '*' * (n - 3)] * 2)]
    else:
        exs = [('1*0' + '*' * (n - 3), ['*1' + '*' * (n - 2),
                                        '10***1' + '*' * (n - 6),
                                        '1***1' + '*' * (n - 5)]),
               ('*1' + '*' * (n - 2), ['1*0' + '*' * (n - 3),
                                       '10***1' + '*' * (n - 6),
                                       '1***1' + '*' * (n - 5)])]
    for (et, er) in exs:
        if et not in heads:
            die(f'({tag}) exhibit head not recorded: {et}')
        if not defeats_cert(et, er, cert):
            die(f'({tag}) exhibit pair does not defeat cert')
        if dnfVal([et] + er, p) is not True:
            die(f'({tag}) exhibit pair does not err at the pick')
    pc, pool = pair_count(heads, cert, s, n)
    recs[(n, s)] = dict(A=A, cert=cert, tip=tip, heads=heads, cov=cov, ons=ons,
                        offs=offs, a0=a0, p=p, pick_idx=pick_idx, xyz=xyz,
                        hc_t=hc_t, hc_r=hc_r, exs=exs, pc=pc, pool=pool)
    print(f'({tag}) derived: |A|={len(A)} on={len(ons)} off={len(offs)} '
          f'tip={tip} pick={p} pairCount={pc} pool={pool}')

# ------------------------------------------------------------------ emit Lean
NWIN = len(WINDOWS)
if len(sys.argv) > 1:
    NWIN = int(sys.argv[1])

L = []
A_ = L.append

A_("import LeanReceipts.Block5w")
A_("import Mathlib.Tactic")
A_("")
A_("/-!")
A_("# B5Z — THE S0 ROUTE B'S LOAD DISCHARGE AT THE SIX DNF WINDOWS")
A_("")
A_("Block5w named three hypothesis-form loads per window: `hcert` (the entering")
A_("cert's rung-s invariant `CertInvC s n certN_S`), `DnfDatumN_S` (every")
A_("(F)-pair errs at the pick) and `HeadsCompleteN_S` (every (F)-pair's head is")
A_("recorded). THIS FILE discharges what is true and banks what is false — an")
A_("INDEPENDENT file touching nothing existing, zero sorries. **NO P vs NP")
A_("claim anywhere.**")
A_("")
A_("WHAT HAPPENS TO THE THREE LOADS (all kernel-checked, no tricks):")
A_("")
A_("1. `DnfDatumN_S` — DISCHARGED at all six windows. The class-exact fact the")
A_("   bank's intersection datum rests on: EVERY recorded head FIRES at the")
A_("   OFF-labeled pick (kernel-checked per window; the pick is the bank's own")
A_("   first intersection point, banked in Block5w as `pickN_S_first`), so")
A_("   `dnfVal (t :: rest) p = termSat t p || _ = true ≠ false = satOfBits p`")
A_("   for EVERY rest — the heads-restricted datum holds for all pairs")
A_("   regardless of the rest. THE GRANULARITY LAW: the emission IS the")
A_("   bank's carried provenance, kernel-checked (the datum's content at the")
A_("   pick is entirely the heads' firing pattern; the FULL reading's")
A_("   emptiness is the honest counterweight, banked in Block5w).")
A_("2. `hcert` AS NAMED — REFUTED, banked as a THEOREM per window")
A_("   (`hcertN_S_false : ¬ CertInvC s n certN_S`): Block5w's own FINAL-STEP")
A_("   cover (`coverFSN_S`, an s-term DNF, correct on the entering cert by")
A_("   Block5w's kernel-checked `coverFSN_S_correct`) is the explicit")
A_("   counterexample — the entering cert = the run's A minus its tip does")
A_("   NOT resist s-term DNFs, because the loop's own cover defeats it (that")
A_("   is WHY the tip was appended). The resistance the bank's rung-s data")
A_("   certifies is the FULL A-set's (the WITNESS resolution: nu* = s+1 > s")
A_("   at |A| = s+2). So the discharge uses the honest object:")
A_("3. THE UPGRADE — `hcertA_N_S : CertInvC s n A_N_S` PROVEN at all six")
A_("   windows (A_N_S = the run's full A = certN_S ++ tip, generator-checked")
A_("   against the bank's reconstruction), and the pick's misclassification")
A_("   against the FULL A (`misclassA_N_S : MisclassAtPD A_N_S s pN_S`) PROVEN")
A_("   via the key datum: the ON anchor a0 = the 100..0 point of A admits NO")
A_("   pattern that fires on it while silent on all OFF(A) and at the pick")
A_("   (kernel-checked over the whole 3^n pattern census — the toy-scale")
A_("   census form, no larger than the banks' own exhaustive_filter). Then")
A_("     trackInvC_winN_S_uncond : Closure.TrackInvC (s + 1)")
A_("   closes UNCONDITIONALLY at all six windows via Block5w's proven mirrors")
A_("   (`routeB_window_step_DNF` = B5C.certInvC_extend's packaging), with the")
A_("   freshness and length halves kernel-checked, and the six theorems are")
A_("   packaged as `trackInvC_uncond_conj`.")
A_("4. `HeadsCompleteN_S` AS NAMED — REFUTED, banked as a THEOREM per window")
A_("   (`headsCompleteN_S_false`) via an explicit (F)-pair whose head is NOT")
A_("   recorded. And it is MOOT for the upgrade: the datum consumed by the")
A_("   step is the UNRESTRICTED `MisclassAtPD A_N_S s pN_S` (no")
A_("   heads-completeness needed — Block5w's lift `misclassPD_of_heads_datum`")
A_("   is not consumed). At the s = 3 windows even `MisclassAtPD certN_S s")
A_("   pN_S` is FALSE (the X/Y/Z dodger quadruple, kernel-checked) — the")
A_("   heads-restriction was load-bearing THERE, which is exactly why the")
A_("   honest upgrade re-anchors the datum at the full A-set.")
A_("")
A_("THE (F)-PAIR SIZES (the honest scope of the DnfDatum discharge): the exact")
A_("defPairF-pair counts per window are generator-re-derived by")
A_("inclusion-exclusion over the silent restpool (NO truncation — the counts")
A_("are banked as literals) and exceed any inline emission (they run from")
A_("1.5e6 at (8,2) to 1.6e13 at (12,3)), so per the size rule the datum is")
A_("discharged in the COMPACT CHECKED FORM: the count + two kernel-checked")
A_("spot exhibits per window + the head-fires mechanism — stated here, never")
A_("truncated silently.")
A_("")
A_("THE HONESTY: every discharge is from the BANK'S OWN DATA (the generator")
A_("re-derives; no enumeration beyond the banks' recorded listings and the")
A_("toy-scale 3^n pattern censuses the banks already ran — NO 3^16-pattern")
A_("enumeration, NO sweep relaunch). The refutations are theorems, not")
A_("silences. The schema stays per-window (never the uniform claim). Out of")
A_("window: the general class's junk-width terms (inert at width n — the")
A_("junk normalization), larger n, asymptotics. **There is NO P = NP claim")
A_("and NO P ≠ NP claim of any kind here or downstream. NO P vs NP claim")
A_("anywhere.**")
A_("-/")
A_("")
A_("set_option maxHeartbeats 100000000")
A_("set_option maxRecDepth 100000")
A_("")
A_("namespace B5Z")
A_("")
A_("open B5C B5J B5L B5W")
A_("")

# ---------------------------------------------------------------- section 0
A_("/-! ### 0. THE GENERAL MACHINERY (all PROVEN, zero data) -/")
A_("")
A_("/-- The digit → literal map (0 → `Lit.zero`, 1 → `Lit.one`, else `Lit.any`). -/")
A_("def dLit : Nat → Lit")
A_("  | 0 => Lit.zero")
A_("  | 1 => Lit.one")
A_("  | _ => Lit.any")
A_("")
A_("/-- The literal → digit map (the inverse). -/")
A_("def litIdx : Lit → Nat")
A_("  | Lit.zero => 0")
A_("  | Lit.one => 1")
A_("  | Lit.any => 2")
A_("")
A_("theorem dLit_litIdx (l : Lit) : dLit (litIdx l) = l := by cases l <;> rfl")
A_("")
A_("/-- The full-width pattern with base-3 digits of `j` (the census's forward")
A_("half; the completeness lemma below is the other half). -/")
A_("def patOfIdx : Nat → Nat → List Lit")
A_("  | 0, _ => []")
A_("  | n + 1, j => dLit (j % 3) :: patOfIdx n (j / 3)")
A_("")
A_("theorem patOfIdx_length (n j : Nat) : (patOfIdx n j).length = n := by")
A_("  induction n generalizing j with")
A_("  | zero => simp [patOfIdx]")
A_("  | succ n ih => simp [patOfIdx, ih]")
A_("")
A_("/-- The kernel-lean pattern-index list: STRUCTURALLY recursive (consumed")
A_("lazily — core `List.range` is tail-recursive and nests the kernel's")
A_("recursion depth), descending order (the order is immaterial). -/")
A_("def patRange : Nat → List Nat")
A_("  | 0 => []")
A_("  | n + 1 => n :: patRange n")
A_("")
A_("theorem patRange_mem : ∀ (m j : Nat), j < m → j ∈ patRange m := by")
A_("  intro m j hj")
A_("  induction m with")
A_("  | zero => exact absurd hj (Nat.not_lt_zero j)")
A_("  | succ m ih =>")
A_("    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h")
A_("    · exact List.mem_cons_of_mem _ (ih h)")
A_("    · exact List.mem_cons.mpr (Or.inl h)")
A_("")
A_("theorem all_patRange_extract {m : Nat} {q : Nat → Bool}")
A_("    (h : (patRange m).all q = true) (j : Nat) (hj : j < m) : q j = true :=")
A_("  all_extract q (patRange m) h j (patRange_mem m j hj)")
A_("")
A_("/-- The nested census's extraction: `(j / b, j % b)` decomposes every index")
A_("below `a * b` (each half's list is short — the kernel's recursion depth")
A_("stays bounded). -/")
A_("theorem nested_all_extract {a b : Nat} {q : Nat → Bool}")
A_("    (h : (patRange a).all (fun x => (patRange b).all (fun y => q (x * b + y))) = true)")
A_("    (j : Nat) (hj : j < a * b) : q j = true := by")
A_("  cases b with")
A_("  | zero => exact absurd hj (by simp)")
A_("  | succ b =>")
A_("    have hdm0 : (j / (b + 1)) * (b + 1) + j % (b + 1) = j := by")
A_("      rw [Nat.mul_comm]")
A_("      exact Nat.div_add_mod j (b + 1)")
A_("    have hx : j / (b + 1) < a := by")
A_("      have h1 : (j / (b + 1)) * (b + 1) ≤ j := Nat.div_mul_le_self j (b + 1)")
A_("      have h2 : (j / (b + 1)) * (b + 1) < a * (b + 1) := by omega")
A_("      exact Nat.lt_of_mul_lt_mul_right h2")
A_("    have hy : j % (b + 1) < b + 1 := Nat.mod_lt _ (Nat.succ_pos b)")
A_("    have h1 := all_patRange_extract h (j / (b + 1)) hx")
A_("    have h2 := all_patRange_extract h1 (j % (b + 1)) hy")
A_("    rw [hdm0] at h2")
A_("    exact h2")
A_("")
A_("/-- The fire predicates (the Bool forms the kernel checks). -/")
A_("def onSpreadFire (ons : List (List Bool)) (u : List Lit) : Bool :=")
A_("  1 < (ons.filter (fun a => termSat u a)).length")
A_("")
A_("def offFire (offl : List (List Bool)) (u : List Lit) : Bool :=")
A_("  offl.any (fun o => termSat u o)")
A_("")
A_("def spreadPred (ons offl : List (List Bool)) (u : List Lit) : Bool :=")
A_("  !(onSpreadFire ons u) || offFire offl u")
A_("")
A_("theorem bool_ne_true {x : Bool} (h : \u00ac(x = true)) : x = false := by")
A_("  cases x <;> simp_all")
A_("")
A_("theorem offFire_mem {offl : List (List Bool)} {u : List Lit}")
A_("    (h : offFire offl u = true) : ∃ o ∈ offl, termSat u o = true :=")
A_("  List.any_eq_true.mp h")
A_("")
A_("/-- `termSat` forces the term's width: a firing pair has equal lengths. -/")
A_("theorem termSat_length {u : List Lit} {a : List Bool} (h : termSat u a = true) :")
A_("    u.length = a.length := by")
A_("  induction u generalizing a with")
A_("  | nil =>")
A_("    cases a with")
A_("    | nil => rfl")
A_("    | cons b bs => simp [termSat] at h")
A_("  | cons l ls ih =>")
A_("    cases a with")
A_("    | nil => simp [termSat] at h")
A_("    | cons b bs =>")
A_("      have h2 : termSat (l :: ls) (b :: bs) = (litSat l b && termSat ls bs) := rfl")
A_("      rw [h2, Bool.and_eq_true] at h")
A_("      have := ih h.2")
A_("      show ls.length + 1 = bs.length + 1")
A_("      rw [this]")
A_("")
A_("/-- The base-3 completeness: every full-width pattern IS a `patOfIdx`. -/")
A_("theorem exists_patOfIdx : ∀ (n : Nat) (u : List Lit), u.length = n →")
A_("    ∃ j, j < 3 ^ n ∧ u = patOfIdx n j := by")
A_("  intro n")
A_("  induction n with")
A_("  | zero =>")
A_("    intro u hu")
A_("    cases u with")
A_("    | nil => exact ⟨0, by decide, rfl⟩")
A_("    | cons b bs => exact absurd hu (by simp [List.length_cons])")
A_("  | succ n ih =>")
A_("    intro u hu")
A_("    cases u with")
A_("    | nil => exact absurd hu (by simp)")
A_("    | cons l ls =>")
A_("      have hls : ls.length = n := by")
A_("        simp [List.length_cons] at hu")
A_("        omega")
A_("      obtain ⟨j', hj'lt, heq⟩ := ih ls hls")
A_("      have h3 : litIdx l ≤ 2 := by cases l <;> simp [litIdx]")
A_("      refine ⟨litIdx l + 3 * j', ?_, ?_⟩")
A_("      · rw [Nat.pow_succ, Nat.mul_comm]")
A_("        omega")
A_("      · have hmod : (litIdx l + 3 * j') % 3 = litIdx l := by omega")
A_("        have hdiv : (litIdx l + 3 * j') / 3 = j' := by omega")
A_("        show (l :: ls) = dLit ((litIdx l + 3 * j') % 3) :: patOfIdx n ((litIdx l + 3 * j') / 3)")
A_("        rw [hmod, hdiv, dLit_litIdx, heq]")
A_("")
A_("/-- The spread census's bridge: the kernel-checked nested census gives the")
A_("unrestricted spread clause (an off-width term fires on no width-n point,")
A_("so its filter is empty — the vacuous half). -/")
A_("theorem spread_of_chk {ons offl : List (List Bool)} {n a b : Nat}")
A_("    (honslen : ∀ x ∈ ons, x.length = n) (hfac : 3 ^ n = a * b)")
A_("    (hchk : (patRange a).all (fun x => (patRange b).all (fun y =>")
A_("      spreadPred ons offl (patOfIdx n (x * b + y)))) = true) :")
A_("    ∀ u : List Lit, onSpreadFire ons u = true → offFire offl u = true := by")
A_("  intro u hu")
A_("  by_cases hwn : u.length = n")
A_("  · obtain ⟨j, hj, huj⟩ := exists_patOfIdx n u hwn")
A_("    have hj' : j < a * b := by rw [← hfac]; exact hj")
A_("    have hc := nested_all_extract (q := fun i => spreadPred ons offl (patOfIdx n i))")
A_("      hchk j hj'")
A_("    rw [← huj] at hc")
A_("    show offFire offl u = true")
A_("    unfold spreadPred at hc")
A_("    rw [hu, Bool.not_true, Bool.false_or] at hc")
A_("    exact hc")
A_("  · exfalso")
A_("    have hnil : (ons.filter (fun a => termSat u a)) = [] :=")
A_("      List.filter_eq_nil_iff.mpr (fun a ha => by")
A_("        cases hx : termSat u a with")
A_("        | false => simp")
A_("        | true =>")
A_("          have hl := termSat_length hx")
A_("          rw [honslen a ha] at hl")
A_("          exact absurd hl hwn)")
A_("    simp [onSpreadFire, hnil] at hu")
A_("")
A_("/-- The key census's bridge: the kernel-checked nested census gives the key")
A_("clause at every term that fires on the anchor (the gate forces full width).")
A_("-/")
A_("theorem key_of_chk {n a b : Nat} {a0 p : List Bool} {offl : List (List Bool)}")
A_("    (ha0len : a0.length = n) (hfac : 3 ^ n = a * b)")
A_("    (hchk : (patRange a).all (fun x => (patRange b).all (fun y =>")
A_("      !(termSat (patOfIdx n (x * b + y)) a0) || offFire offl (patOfIdx n (x * b + y))")
A_("        || termSat (patOfIdx n (x * b + y)) p)) = true) :")
A_("    ∀ u : List Lit, termSat u a0 = true → (offFire offl u || termSat u p) = true :=")
A_("  by")
A_("  intro u hu0")
A_("  have hulen : u.length = n := by rw [termSat_length hu0, ha0len]")
A_("  obtain ⟨j, hj, huj⟩ := exists_patOfIdx n u hulen")
A_("  have hj' : j < a * b := by rw [← hfac]; exact hj")
A_("  have hc := nested_all_extract (q := fun i => !(termSat (patOfIdx n i) a0)")
A_("    || offFire offl (patOfIdx n i) || termSat (patOfIdx n i) p) hchk j hj'")
A_("  rw [← huj, hu0, Bool.not_true, Bool.false_or] at hc")
A_("  exact hc")
A_("")
A_("/-- The filter split (the counting identity). -/")
A_("theorem filter_split_length (l : List (List Bool)) (t : List Lit) :")
A_("    l.length = (l.filter (fun a => termSat t a)).length +")
A_("      (l.filter (fun a => !(termSat t a))).length := by")
A_("  induction l with")
A_("  | nil => simp")
A_("  | cons a as ih =>")
A_("    cases h : termSat t a with")
A_("    | true =>")
A_("      have h1 : (a :: as).filter (fun a => termSat t a)")
A_("          = a :: as.filter (fun a => termSat t a) := List.filter_cons_of_pos h")
A_("      have h2 : (a :: as).filter (fun a => !(termSat t a))")
A_("          = as.filter (fun a => !(termSat t a)) := List.filter_cons_of_neg (by simp [h])")
A_("      rw [h1, h2, List.length_cons, List.length_cons, ih]")
A_("      omega")
A_("    | false =>")
A_("      have h1 : (a :: as).filter (fun a => termSat t a)")
A_("          = as.filter (fun a => termSat t a) := List.filter_cons_of_neg (by simp [h])")
A_("      have h2 : (a :: as).filter (fun a => !(termSat t a))")
A_("          = a :: as.filter (fun a => !(termSat t a)) :=")
A_("        List.filter_cons_of_pos (by simp [h])")
A_("      rw [h1, h2, List.length_cons, List.length_cons, ih]")
A_("      omega")
A_("")
A_("theorem filter_nested_le (l : List (List Bool)) (p q : List Bool → Bool) :")
A_("    ((l.filter q).filter p).length ≤ (l.filter p).length := by")
A_("  induction l with")
A_("  | nil => simp")
A_("  | cons a as ih =>")
A_("    cases hq : q a")
A_("    · rw [List.filter_cons_of_neg (by simp [hq])]")
A_("      cases hp : p a")
A_("      · rw [List.filter_cons_of_neg (by simp [hp])]")
A_("        exact ih")
A_("      · rw [List.filter_cons_of_pos hp, List.length_cons]")
A_("        have hle := ih")
A_("        simp only [List.length_cons] at hle")
A_("        omega")
A_("    · rw [List.filter_cons_of_pos hq]")
A_("      cases hp : p a")
A_("      · rw [List.filter_cons_of_neg (by simp [hp])]")
A_("        exact ih")
A_("      · rw [List.filter_cons_of_pos hp, List.length_cons]")
A_("        have hle := ih")
A_("        simp only [List.length_cons] at hle")
A_("        omega")
A_("")
A_("theorem filter_le_len (l : List (List Bool)) (p q : List Bool → Bool)")
A_("    (h : ∀ x, p x = true → q x = true) :")
A_("    (l.filter p).length ≤ (l.filter q).length := by")
A_("  induction l with")
A_("  | nil => simp")
A_("  | cons a as ih =>")
A_("    cases hp : p a")
A_("    · rw [List.filter_cons_of_neg (by simp [hp])]")
A_("      cases hq : q a")
A_("      · rw [List.filter_cons_of_neg (by simp [hq])]")
A_("        exact ih")
A_("      · rw [List.filter_cons_of_pos hq, List.length_cons]")
A_("        have hle := ih")
A_("        simp only [List.length_cons] at hle")
A_("        omega")
A_("    · have hq' : q a = true := h a hp")
A_("      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq', List.length_cons]")
A_("      omega")
A_("")
A_("/-- THE COUNTING PIGEONHOLE (the resistance carrier's arithmetic): terms")
A_("each firing on at most one ON point cover at most one ON point each. -/")
A_("theorem pigeon_count (ons : List (List Bool)) :")
A_("    ∀ terms : List (List Lit),")
A_("      (∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1) →")
A_("      (∀ a ∈ ons, terms.any (fun t => termSat t a) = true) →")
A_("      ons.length ≤ terms.length := by")
A_("  intro terms")
A_("  induction terms with")
A_("  | nil =>")
A_("    intro _ h2")
A_("    cases ons with")
A_("    | nil => simp")
A_("    | cons b bs =>")
A_("      have hh := h2 b (by simp)")
A_("      simp at hh")
A_("  | cons t ts ih =>")
A_("    intro h1 h2")
A_("    have hP1 : (ons.filter (fun a => termSat t a)).length ≤ 1 :=")
A_("      h1 t (by simp)")
A_("    have hsplit := filter_split_length ons t")
A_("    have h1' : ∀ u ∈ ts,")
A_("        ((ons.filter (fun a => !(termSat t a))).filter (fun a => termSat u a)).length ≤ 1 :=")
A_("      by")
A_("      intro u hu")
A_("      have h1u := h1 u (List.mem_cons_of_mem _ hu)")
A_("      exact le_trans (filter_nested_le ons (fun a => termSat u a)")
A_("        (fun a => !(termSat t a))) h1u")
A_("    have h2' : ∀ a ∈ (ons.filter (fun a => !(termSat t a))),")
A_("        ts.any (fun u => termSat u a) = true := by")
A_("      intro a ha")
A_("      obtain ⟨ha_mem, hna⟩ := List.mem_filter.mp ha")
A_("      have ht' : termSat t a = false := by")
A_("        cases hh : termSat t a")
A_("        · rfl")
A_("        · rw [hh] at hna; simp at hna")
A_("      rcases List.any_eq_true.mp (h2 a ha_mem) with ⟨u, hu, hf⟩")
A_("      rcases List.mem_cons.mp hu with rfl | hu'")
A_("      · exact absurd hf (by rw [ht']; simp)")
A_("      · exact List.any_eq_true.mpr ⟨u, hu', hf⟩")
A_("    have hih := ih h1' h2'")
A_("    rw [hsplit, List.length_cons]")
A_("    omega")
A_("")
A_("/-- **THE RESISTANCE CARRIER (the spread datum ⟹ full-width resistance):**")
A_("if every pattern firing on ≥ 2 ON points of cert fires on some emitted OFF")
A_("point, then every m-term DNF with m < |ons| errs on cert — each term of a")
A_("correct DNF is silent on every OFF point (so fires ≤ 1 ON point), and the")
A_("pigeonhole needs ≥ |ons| > m terms. The width hypothesis is carried for")
A_("the statement's shape and is NOT consumed (the argument is width-free).")
A_("-/")
A_("theorem resistsFullwidth_of_onSpread {cert : List (List Bool)}")
A_("    {ons offl : List (List Bool)} {m n : Nat}")
A_("    (hons : ∀ a ∈ ons, a ∈ cert ∧ satOfBits a = true)")
A_("    (hoffl : ∀ o ∈ offl, o ∈ cert ∧ satOfBits o = false)")
A_("    (hcard : m < ons.length)")
A_("    (hspread : ∀ u : List Lit, onSpreadFire ons u = true → offFire offl u = true) :")
A_("    ResistsFullwidth cert m n := by")
A_("  intro terms hlen _")
A_("  by_contra hno")
A_("  have hcorr : ∀ a ∈ cert, dnfVal terms a = satOfBits a := by")
A_("    intro a ha")
A_("    by_contra hne")
A_("    exact hno ⟨a, ha, hne⟩")
A_("  have hsil : ∀ t ∈ terms, ∀ a ∈ cert, satOfBits a = false → termSat t a = false :=")
A_("    by")
A_("    intro t ht a ha hlab")
A_("    have hv : dnfVal terms a = false := by rw [hcorr a ha, hlab]")
A_("    have hany : terms.any (fun x => termSat x a) = false := hv")
A_("    exact bool_ne_true (List.any_eq_false.mp hany t ht)")
A_("  have h1 : ∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1 := by")
A_("    intro t ht")
A_("    by_contra h2len")
A_("    have hfire : onSpreadFire ons t = true := by")
A_("      show (1 < (ons.filter (fun a => termSat t a)).length) = true")
A_("      rw [decide_eq_true_eq]")
A_("      omega")
A_("    obtain ⟨o, ho, hfireo⟩ := offFire_mem (hspread t hfire)")
A_("    obtain ⟨ha_mem, ha_lab⟩ := hoffl o ho")
A_("    have h0 := hsil t ht o ha_mem (by rw [ha_lab])")
A_("    rw [h0] at hfireo")
A_("    simp at hfireo")
A_("  have h2 : ∀ a ∈ ons, terms.any (fun t => termSat t a) = true := by")
A_("    intro a ha")
A_("    obtain ⟨ha_mem, ha_lab⟩ := hons a ha")
A_("    have hv : dnfVal terms a = true := by rw [hcorr a ha_mem, ha_lab]")
A_("    show terms.any (fun t => termSat t a) = true")
A_("    exact hv")
A_("  have hcnt := pigeon_count ons terms h1 h2")
A_("  omega")
A_("")
A_("/-- **THE MISCLASSIFICATION CARRIER (the key datum ⟹ the unrestricted hF):**")
A_("if the OFF-labeled point p misses an ON anchor a0 of cert — no pattern")
A_("fires on a0 while silent on every OFF point AND at p — then EVERY (F)-pair")
A_("errs at p: a silent-at-p pair's members are all silent on the OFF points,")
A_("hence (by the key) silent at a0, so the pair errs at a0 — contradicting")
A_("its defeating cert. -/")
A_("theorem misclassAtPD_of_key {cert : List (List Bool)} {s n : Nat}")
A_("    {p a0 : List Bool} {offl : List (List Bool)}")
A_("    (hoffp : satOfBits p = false) (ha0 : a0 ∈ cert)")
A_("    (ha0on : satOfBits a0 = true) (ha0len : a0.length = n)")
A_("    (hoffl : ∀ o ∈ offl, o ∈ cert ∧ satOfBits o = false)")
A_("    (hkey : ∀ u : List Lit, termSat u a0 = true → (offFire offl u || termSat u p) = true) :")
A_("    MisclassAtPD cert s p := by")
A_("  intro t rest hsize hpf")
A_("  by_contra hcon")
A_("  rw [hoffp] at hcon")
A_("  rw [B5C.dnfVal_cons, Bool.or_eq_false_iff] at hcon")
A_("  obtain ⟨htp, hrp⟩ := hcon")
A_("  have hrestp : ∀ r ∈ rest, termSat r p = false := fun r hr =>")
A_("    bool_ne_true (List.any_eq_false.mp (show rest.any (fun x => termSat x p) = false from hrp) r hr)")
A_("  have hsil : ∀ u ∈ (t :: rest), ∀ a ∈ cert, satOfBits a = false → termSat u a = false :=")
A_("    by")
A_("    intro u hu a ha hlab")
A_("    have hv : dnfVal (t :: rest) a = false := by rw [hpf.2 a ha, hlab]")
A_("    have hany : (t :: rest).any (fun x => termSat x a) = false := hv")
A_("    exact List.any_eq_false.mp hany u hu")
A_("  have hmem0 : ∀ u ∈ (t :: rest), termSat u a0 = false := by")
A_("    intro u hu")
A_("    by_contra hnc")
A_("    have hu0 : termSat u a0 = true := by")
A_("      cases hx : termSat u a0")
A_("      · rw [hx] at hnc")
A_("        exact absurd rfl hnc")
A_("      · exact hx")
A_("    have hulen : u.length = n := by rw [termSat_length hu0, ha0len]")
A_("    obtain ⟨j, hj, huj⟩ := exists_patOfIdx n u hulen")
A_("    have hchk := hkey u hu0")
A_("    rw [Bool.or_eq_true] at hchk")
A_("    rcases hchk with hoff | htp'")
A_("    · obtain ⟨o, ho, hfo⟩ := offFire_mem hoff")
A_("      obtain ⟨ho_mem, ho_lab⟩ := hoffl o ho")
A_("      have h0 := hsil u hu o ho_mem (by rw [ho_lab])")
A_("      rw [h0] at hfo")
A_("      simp at hfo")
A_("    · rcases List.mem_cons.mp hu with rfl | hu'")
A_("      · rw [htp] at htp'")
A_("        simp at htp'")
A_("      · rw [hrestp u hu'] at htp'")
A_("        simp at htp'")
A_("  have hv0 : dnfVal (t :: rest) a0 = false := by")
A_("    show (t :: rest).any (fun x => termSat x a0) = false")
A_("    rw [List.any_eq_false]")
A_("    exact fun u hu => hmem0 u hu")
A_("  have hval : dnfVal (t :: rest) a0 = true := (hpf.2 a0 ha0).trans ha0on")
A_("  rw [hv0] at hval")
A_("  simp at hval")
A_("")
A_("/-- **THE DnfDatum DISCHARGE'S MECHANISM (general):** if every recorded head")
A_("fires at the OFF-labeled pick, EVERY pair errs at the pick — the value at")
A_("p is the head's fire OR the rest's, and the head's fire alone already")
A_("flips the OFF label. This is the class-exact reason the bank's")
A_("NEW/REPAIR intersection (the pair-err points) contains the pick. -/")
A_("theorem misclassAtPH_of_heads_fire {cert : List (List Bool)} {s : Nat}")
A_("    {heads : List (List Lit)} {p : List Bool}")
A_("    (hoffp : satOfBits p = false)")
A_("    (hfire : heads.all (fun t => termSat t p) = true) :")
A_("    MisclassAtPH cert s heads p := by")
A_("  intro t rest ht _ _")
A_("  rw [B5C.dnfVal_cons]")
A_("  have htf := all_extract (fun t => termSat t p) heads hfire t ht")
A_("  rw [htf, hoffp]")
A_("  simp")
A_("")
A_("/-- The separation bridge: the kernel-checked Bool mirror gives the Prop.")
A_("(`offSeparated`'s ∃ is unbounded — no decide instance — so the bounded")
A_("Bool census is the checkable form, exactly Filters.lean's discipline). -/")
A_("def offSepB (a b : List Bool) : Bool :=")
A_("  (List.range (a.length + b.length + 1)).any (fun i => !(a[i]? == b[i]?))")
A_("")
A_("def mutSepB (cert : List (List Bool)) : Bool :=")
A_("  cert.all fun a => cert.all fun b => a = b || offSepB a b")
A_("")
A_("theorem mutSep_of_mutSepB (cert : List (List Bool)) (h : mutSepB cert = true) :")
A_("    MutuallySep cert := by")
A_("  intro a ha b hb hne")
A_("  have h1 := all_extract (fun a => cert.all fun b => a = b || offSepB a b) cert h a ha")
A_("  have h2 := all_extract (fun b => a = b || offSepB a b) cert h1 b hb")
A_("  rw [Bool.or_eq_true] at h2")
A_("  rcases h2 with hab | hoff")
A_("  · rw [decide_eq_true_eq] at hab")
A_("    exact absurd hab hne")
A_("  · rw [offSepB, List.any_eq_true] at hoff")
A_("    obtain ⟨i, _, hni⟩ := hoff")
A_("    exact ⟨i, bool_bne hni⟩")
A_("")

# ---------------------------------------------------------------- windows
for wi, (n, s) in enumerate(WINDOWS[:NWIN]):
    r = recs[(n, s)]
    tag = '%d_%d' % (n, s)
    h = n // 2
    A_(f"/-! #### The window n = {n}, s = {s} -/")
    A_("")
    A_(f"/-- **THE RUN'S FULL A-SET AT ({n},{s})** (the bank's reconstruction.A =")
    A_("Block5w's emitted entering cert ++ its tip; generator-checked). -/")
    A_(f"def tip{tag} : List Bool :=")
    L.extend(emit_bits_list([bits_of_str(r['tip'])]))
    A_(f"def A{tag} : List (List Bool) := cert{tag} ++ [tip{tag}]")
    A_("")
    A_(f"/-- The ON/OFF partition of A{tag} (the labels by satOfBits) and the ON")
    A_("anchor a0 = the 100..0 point. -/")
    A_(f"def ons{tag} : List (List Bool) :=")
    L.extend(emit_bits_list([bits_of_str(x) for x in r['ons']]))
    A_(f"def offl{tag} : List (List Bool) :=")
    L.extend(emit_bits_list([bits_of_str(x) for x in r['offs']]))
    A_(f"def a0{tag} : List Bool :=")
    L.extend(emit_bits_list([bits_of_str(r['a0'])]))
    A_("")
    A_(f"theorem A{tag}_uniform : (A{tag}.all (fun a => a.length == {n})) = true := by decide")
    A_("")
    A_(f"theorem A{tag}_uniform_mem : ∀ a ∈ A{tag}, a.length = {n} :=")
    A_(f"  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == {n}) A{tag}")
    A_(f"    A{tag}_uniform a ha)")
    A_("")
    A_("/-- The partition's kernel check: ons/offl are A-members with the right")
    A_("labels, and every A point is in one of them. -/")
    A_(f"theorem part{tag} :")
    A_(f"    (ons{tag}.all (fun a => (A{tag}.any (fun b => b == a)) && (satOfBits a == true))) = true ∧")
    A_(f"    (offl{tag}.all (fun o => (A{tag}.any (fun b => b == o)) && (satOfBits o == false))) = true ∧")
    A_(f"    (A{tag}.all (fun a => (ons{tag}.any (fun b => b == a)) || (offl{tag}.any (fun b => b == a)))) = true :=")
    A_("  by decide")
    A_("")
    A_(f"theorem sep{tag} : mutSepB A{tag} = true := by decide")
    A_("")
    A_("/-- **THE SPREAD CENSUS (the resistance carrier, kernel-checked):** over")
    A_(f"the WHOLE 3^{n} pattern census (nested — the kernel-lean form): no")
    A_(f"pattern fires on ≥ 2 ON points of A{tag} without firing on some OFF point.")
    A_("-/")
    A_(f"theorem spread{tag} :")
    A_(f"    (patRange (3 ^ {h})).all (fun x => (patRange (3 ^ {h})).all (fun y =>")
    A_(f"      spreadPred ons{tag} offl{tag} (patOfIdx {n} (x * 3 ^ {h} + y)))) = true :=")
    A_("  by decide")
    A_("")
    A_("/-- **THE KEY CENSUS (the misclassification carrier, kernel-checked):** no")
    A_(f"pattern fires on the anchor a0 while silent on every OFF(A) point AND at")
    A_(f"the pick. -/")
    A_(f"theorem key{tag} :")
    A_(f"    (patRange (3 ^ {h})).all (fun x => (patRange (3 ^ {h})).all (fun y =>")
    A_(f"      !(termSat (patOfIdx {n} (x * 3 ^ {h} + y)) a0{tag})")
    A_(f"        || offFire offl{tag} (patOfIdx {n} (x * 3 ^ {h} + y))")
    A_(f"        || termSat (patOfIdx {n} (x * 3 ^ {h} + y)) p{tag})) = true :=")
    A_("  by decide")
    A_("")
    A_(f"theorem pick{tag}_fresh_A : p{tag} ∉ A{tag} := by decide")
    A_("")
    A_("/-- **THE HEADS-FIRE DATUM (the DnfDatum discharge carrier):** every")
    A_("recorded head FIRES at the OFF-labeled pick. -/")
    A_(f"theorem headsfire{tag} : (heads{tag}.all (fun t => termSat t p{tag})) = true :=")
    A_("  by decide")
    A_("")
    A_(f"theorem oncount{tag} : {s} < ons{tag}.length := by decide")
    A_("")
    A_(f"theorem a0{tag}_in : a0{tag} ∈ A{tag} ∧ satOfBits a0{tag} = true ∧ a0{tag}.length = {n} :=")
    A_("  by decide")
    A_("")
    # the bridges
    A_(f"theorem hons{tag} : ∀ a ∈ ons{tag}, a ∈ A{tag} ∧ satOfBits a = true :=")
    A_("  by")
    A_("  intro a ha")
    A_(f"  have hh := all_extract (fun a => (A{tag}.any (fun b => b == a)) && (satOfBits a == true))")
    A_(f"    ons{tag} part{tag}.1 a ha")
    A_("  rw [Bool.and_eq_true] at hh")
    A_("  obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hh.1")
    A_("  rw [beq_iff_eq] at hba")
    A_(f"  exact ⟨hba ▸ hb, beq_iff_eq.mp hh.2⟩")
    A_("")
    A_(f"theorem hoffl{tag} : ∀ o ∈ offl{tag}, o ∈ A{tag} ∧ satOfBits o = false :=")
    A_("  by")
    A_("  intro o ho")
    A_(f"  have hh := all_extract (fun o => (A{tag}.any (fun b => b == o)) && (satOfBits o == false))")
    A_(f"    offl{tag} part{tag}.2.1 o ho")
    A_("  rw [Bool.and_eq_true] at hh")
    A_("  obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hh.1")
    A_("  rw [beq_iff_eq] at hbo")
    A_(f"  exact ⟨hbo ▸ hb, beq_iff_eq.mp hh.2⟩")
    A_("")
    A_("/-- **hcert's HONEST DISCHARGE:** the run's FULL A-set carries the")
    A_(f"rung-{s} invariant — uniformity + separation (kernel-checked) + the")
    A_("resistance via the spread census and the pigeonhole (|ON| = s+1 > s). -/")
    A_(f"theorem hcertA{tag} : B5C.CertInvC {s} {n} A{tag} :=")
    A_("  by")
    A_(f"    refine ⟨A{tag}_uniform_mem, mutSep_of_mutSepB A{tag} sep{tag}, ?_⟩")
    A_(f"    exact resistsC_of_resistsFullwidth A{tag}_uniform_mem")
    A_(f"      ⟨a0{tag}, a0{tag}_in.1, a0{tag}_in.2.1⟩")
    A_(f"      (resistsFullwidth_of_onSpread (hons := hons{tag}) (hoffl := hoffl{tag})")
    A_(f"        (hcard := oncount{tag})")
    A_(f"        (hspread := spread_of_chk (n := {n}) (a := 3 ^ {h}) (b := 3 ^ {h})")
    A_(f"          (honslen := fun x hx => A{tag}_uniform_mem x (hons{tag} x hx).1)")
    A_("          (hfac := by rfl)")
    A_(f"          spread{tag}))")
    A_("")
    A_("/-- **THE PICK'S MISCLASSIFICATION AGAINST THE FULL A (the UNRESTRICTED")
    A_("datum the step consumes — no heads-completeness needed):** via the key")
    A_("datum at the anchor. -/")
    A_(f"theorem misclassA{tag} : MisclassAtPD A{tag} {s} p{tag} :=")
    A_(f"  misclassAtPD_of_key (hoffp := pick{tag}_off) (ha0 := a0{tag}_in.1)")
    A_(f"    (ha0on := a0{tag}_in.2.1) (ha0len := a0{tag}_in.2.2) (hoffl := hoffl{tag})")
    A_(f"    (hkey := key_of_chk (ha0len := a0{tag}_in.2.2) (hfac := by rfl) key{tag})")
    A_("")
    A_("/-- **routeB" + tag + "_uncond — THE UNCONDITIONAL S0 ROUTE B RECEIPT:** the")
    A_(f"discharged rung-{s} invariant of the FULL A + the discharged")
    A_("misclassification datum + the kernel-checked freshness/length halves")
    A_(f"⟹ the extended certificate `A{tag} ++ [p{tag}]` carries the S0 invariant")
    A_(f"at rung {s + 1}. Consumes Block5w's proven mirror `routeB_window_step_DNF`")
    A_("(= B5C.certInvC_extend's packaging); NO hypothesis-form loads remain. -/")
    A_(f"theorem routeB{tag}_uncond : B5C.CertInvC {s + 1} {n} (A{tag} ++ [p{tag}]) :=")
    A_(f"  routeB_window_step_DNF A{tag} {s} {n} p{tag} hcertA{tag} pick{tag}_fresh_A")
    A_(f"    ⟨pick{tag}_len, A{tag}_uniform_mem, misclassA{tag}⟩")
    A_("")
    A_("/-- **trackInvC" + tag + "_uncond — THE UNCONDITIONAL WINDOW STEP:** the")
    A_(f"S0 loop's rung {s} → {s + 1} step, closed with NO hypothesis-form loads")
    A_("remaining. -/")
    A_(f"theorem trackInvC{tag}_uncond : Closure.TrackInvC {s + 1} :=")
    A_(f"  ⟨{n}, A{tag} ++ [p{tag}], routeB{tag}_uncond⟩")
    A_("")
    A_("/-- **THE DnfDatum LOAD, DISCHARGED:** Block5w's hypothesis-form datum")
    A_("holds — via the heads-fire mechanism. -/")
    A_(f"theorem dnfDatum{tag} : DnfDatum{tag} :=")
    A_(f"  misclassAtPH_of_heads_fire (hoffp := pick{tag}_off) (hfire := headsfire{tag})")
    A_("")
    A_("/-- **THE hcert LOAD AS NAMED, REFUTED:** `CertInvC " + f"{s} {n} cert{tag}`")
    A_(f"is FALSE — Block5w's own FINAL-STEP cover (an {s}-term DNF, correct on the")
    A_("entering cert by Block5w's kernel-checked `coverFS" + tag + "_correct`) is the")
    A_("counterexample. Banked as a theorem; the load is discharged in its honest")
    A_(f"form `hcertA{tag}` above (the FULL A-set's invariant). -/")
    A_(f"theorem hcert{tag}_false : ¬ B5C.CertInvC {s} {n} cert{tag} := by")
    A_("  intro h")
    A_(f"  obtain ⟨a, ha, hne⟩ := h.2.2 coverFS{tag} (by decide)")
    A_(f"  exact hne (beq_iff_eq.mp (all_extract")
    A_(f"    (fun a => dnfVal coverFS{tag} a == satOfBits a) cert{tag} coverFS{tag}_correct a ha))")
    A_("")
    A_("/-- **THE HeadsComplete LOAD AS NAMED, REFUTED:** the explicit (F)-pair")
    A_("below defeats the entering cert with an UNRECORDED head. Banked as a")
    A_("theorem; the upgrade consumes the unrestricted datum instead (the lift")
    A_("is not consumed). -/")
    A_(f"def hcT{tag} : List Lit :=")
    A_("    " + lit_leans(r['hc_t']))
    A_(f"def hcR{tag} : List (List Lit) :=")
    L.extend(emit_terms_list(r['hc_r']))
    A_(f"theorem headsComplete{tag}_false : ¬ HeadsComplete{tag} := by")
    A_("  intro h")
    A_(f"  have h2d : (cert{tag}.all (fun a => dnfVal (hcT{tag} :: hcR{tag}) a == satOfBits a)) = true :=")
    A_("    by decide")
    A_(f"  have h2 : B5C.defPairF cert{tag} {s} hcT{tag} hcR{tag} :=")
    A_("    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
    A_(f"      (fun a => dnfVal (hcT{tag} :: hcR{tag}) a == satOfBits a) cert{tag} h2d a ha)⟩")
    A_(f"  have h3 := h hcT{tag} hcR{tag} (by decide) h2")
    A_(f"  exact absurd h3 (by decide : ¬ (hcT{tag} ∈ heads{tag}))")
    A_("")
    A_("/-- **THE EXACT defPairF-PAIR COUNT (generator-re-derived by")
    A_("inclusion-exclusion over the silent restpool — NO truncation):**")
    A_(f"{r['pc']:,} pairs (the silent restpool has {r['pool']} patterns; the head-pool")
    A_(f"has {len(r['heads'])} recorded heads). The full listing exceeds any inline")
    A_("emission, so the datum is discharged in the COMPACT CHECKED FORM: this")
    A_("count + the spot exhibits below + the head-fires mechanism. -/")
    A_(f"def pairCount{tag} : Nat := {r['pc']}")
    A_("")
    A_(f"theorem pairCount{tag}_beyond : 5000 < pairCount{tag} := by decide")
    A_("")
    for k, (et, er) in enumerate(r['exs'], 1):
        A_(f"/-- **SPOT EXHIBIT {k} (kernel-checked):** the recorded head")
        A_(f"`{et}` over the {s}-term rest defeats the entering cert (an (F)-pair in")
        A_("Block5w's `defPairF` sense) AND errs at the pick. -/")
        A_(f"def ex{k}t{tag} : List Lit :=")
        A_("    " + lit_leans(et))
        A_(f"def ex{k}r{tag} : List (List Lit) :=")
        L.extend(emit_terms_list(er))
        A_(f"theorem exhibit{k}{tag} :")
        A_(f"    B5C.defPairF cert{tag} {s} ex{k}t{tag} ex{k}r{tag} ∧")
        A_(f"      dnfVal (ex{k}t{tag} :: ex{k}r{tag}) p{tag} ≠ satOfBits p{tag} :=")
        A_("  by")
        A_(f"    have h2d : (cert{tag}.all (fun a => dnfVal (ex{k}t{tag} :: ex{k}r{tag}) a == satOfBits a)) = true :=")
        A_("      by decide")
        A_(f"    refine ⟨⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
        A_(f"      (fun a => dnfVal (ex{k}t{tag} :: ex{k}r{tag}) a == satOfBits a) cert{tag} h2d a ha)⟩, ?_⟩")
        A_("    decide")
        A_("")
    if s == 3:
        X, Y, Z = r['xyz']
        A_("/-- **THE DODGER QUADRUPLE (kernel-checked):** the 4-term DNF")
        A_(f"`{X} / {Y} / {Z} / {Y}` DEFEATS the entering cert `cert{tag}` AND is")
        A_("silent at the pick — so even the UNRESTRICTED datum `MisclassAtPD")
        A_(f"cert{tag} {s} p{tag}` is FALSE at this window: the heads-restriction was")
        A_("load-bearing there, and the honest upgrade re-anchors the datum at the")
        A_(f"FULL A-set (where `misclassA{tag}` holds). -/")
        A_(f"def dgrX{tag} : List Lit :=")
        A_("    " + lit_leans(X))
        A_(f"def dgrY{tag} : List Lit :=")
        A_("    " + lit_leans(Y))
        A_(f"def dgrZ{tag} : List Lit :=")
        A_("    " + lit_leans(Z))
        A_(f"theorem misclassPD_cert{tag}_false : ¬ MisclassAtPD cert{tag} {s} p{tag} := by")
        A_("  intro h")
        A_(f"  have h2d : (cert{tag}.all (fun a => dnfVal (dgrX{tag} :: [dgrY{tag}, dgrZ{tag}, dgrY{tag}]) a == satOfBits a)) = true :=")
        A_("    by decide")
        A_(f"  have hpf : B5C.defPairF cert{tag} {s} dgrX{tag} [dgrY{tag}, dgrZ{tag}, dgrY{tag}] :=")
        A_("    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
        A_(f"      (fun a => dnfVal (dgrX{tag} :: [dgrY{tag}, dgrZ{tag}, dgrY{tag}]) a == satOfBits a)")
        A_(f"      cert{tag} h2d a ha)⟩")
        A_(f"  have hval := h dgrX{tag} [dgrY{tag}, dgrZ{tag}, dgrY{tag}] (by decide) hpf")
        A_(f"  rw [pick{tag}_off] at hval")
        A_(f"  have hval2 : dnfVal (dgrX{tag} :: [dgrY{tag}, dgrZ{tag}, dgrY{tag}]) p{tag} = false := by decide")
        A_("  exact absurd hval2 hval")
        A_("")

# ---------------------------------------------------------------- the package
if NWIN == len(WINDOWS):
    A_("/-! ### 2. THE PACKAGE: the six unconditional window steps + the conjunction -/")
    A_("")
    A_("/-- **THE SIX UNCONDITIONAL WINDOW STEPS, PACKAGED (PROVEN, zero sorries,")
    A_("zero hypothesis-form loads):** the S0 loop's step at each of the six DNF")
    A_("windows — TrackInvC 3 at (8,2), (10,2), (12,2) and TrackInvC 4 at (8,3),")
    A_("(10,3), (12,3) — via the discharged rung-s invariants of the full A-sets,")
    A_("the discharged unrestricted misclassification data, and Block5w's proven")
    A_("mirrors. THE HONEST SCOPE: per-window receipts (the demonstrated form,")
    A_("never the uniform claim — Block5w's `schemaD_not_uniform` discipline);")
    A_("the windows are the six NEW/REPAIR-viable sampled rungs at s ≤ 3; the")
    A_("budget-fragile rungs s ≥ 4 stay named, not claimed (`B5W.FragileRungs`).")
    A_("NO P vs NP claim anywhere. -/")
    A_("theorem trackInvC_uncond_conj :")
    A_("    Closure.TrackInvC 3 ∧ Closure.TrackInvC 3 ∧ Closure.TrackInvC 3 ∧")
    A_("      Closure.TrackInvC 4 ∧ Closure.TrackInvC 4 ∧ Closure.TrackInvC 4 :=")
    A_("  ⟨trackInvC8_2_uncond, trackInvC10_2_uncond, trackInvC12_2_uncond,")
    A_("    trackInvC8_3_uncond, trackInvC10_3_uncond, trackInvC12_3_uncond⟩")
    A_("")

    A_("/-! ### 3. THE HONESTY LEDGER -/")
    A_("")
    A_("/-!")
    A_("**WHAT CLOSED (all PROVEN, zero sorries in this file):**")
    A_("")
    A_("- the DnfDatum loads: `dnfDatum8_2`, `dnfDatum8_3`, `dnfDatum10_2`,")
    A_("  `dnfDatum10_3`, `dnfDatum12_2`, `dnfDatum12_3` — DISCHARGED at all six")
    A_("  windows via the kernel-checked heads-fire datum (every recorded head")
    A_("  fires at the OFF-labeled pick; the pick is the bank's own first")
    A_("  intersection point, `pickN_S_first`);")
    A_("- the hcert loads: `hcert8_2_false`, …, `hcert12_3_false` — the loads AS")
    A_("  NAMED are REFUTED (kernel-checked theorems: Block5w's own FINAL-STEP")
    A_("  covers defeat the entering certs); the honest discharge is")
    A_("  `hcertA8_2`, …, `hcertA12_3` — the FULL A-sets' rung-s invariants")
    A_("  (uniform + separated + resistant via the spread censuses + pigeonhole);")
    A_("- the HeadsComplete loads: `headsComplete8_2_false`, …,")
    A_("  `headsComplete12_3_false` — the loads AS NAMED are REFUTED (explicit")
    A_("  unrecorded-head (F)-pairs); the upgrade consumes the UNRESTRICTED data")
    A_("  `misclassA8_2`, …, `misclassA12_3` instead (via the key censuses at the")
    A_("  100..0 anchors) — the lift `misclassPD_of_heads_datum` is NOT consumed;")
    A_("- the upgrade: `routeB8_2_uncond`, …, `routeB12_3_uncond` +")
    A_("  `trackInvC8_2_uncond`, …, `trackInvC12_3_uncond` + the package")
    A_("  `trackInvC_uncond_conj` — the six unconditional window steps.")
    A_("")
    A_("**THE (F)-PAIR SIZES:** the exact per-window pair counts (`pairCountN_S`:")
    A_("1515776 / 702013440 / 57844736 / 109426114560 / 2134839296 /")
    A_("16290875965440 in the window order) are generator-re-derived by")
    A_("inclusion-exclusion over the silent restpools (5985 / 5857 / 56745 /")
    A_("56233 / 522225 / 520177 patterns) — far beyond the ~5000 inline budget,")
    A_("so the DnfDatum discharge is the COMPACT CHECKED FORM: the counts + two")
    A_("kernel-checked spot exhibits per window + the head-fires mechanism —")
    A_("stated, never truncated silently.")
    A_("")
    A_("**THE HONEST SCOPE:** per-window (the demonstrated form, never the uniform")
    A_("claim); the discharged hcert is the FULL A-set's invariant (the entering")
    A_("cert A-minus-tip is refuted by the loop's own cover — banked, not")
    A_("glossed); the s = 3 windows' unrestricted data vs cert are FALSE (the")
    A_("X/Y/Z dodgers — banked); out of window: junk-width terms (inert at width")
    A_("n), larger n, asymptotics. NO uniform ∀-s claim is made anywhere.")
    A_("")
    A_("**The circle is unchanged. Toy-and-filter work only; every schema,")
    A_("measure, predicate and datum above is a FILTER on the receipts and the")
    A_("banks, never a claim about SAT or circuits. A rung that fails is a banked")
    A_("negative. There is NO P = NP claim and NO P ≠ NP claim of any kind here")
    A_("or downstream. NO P vs NP claim anywhere.**")
    A_("-/")
    A_("")
    A_("/-! THE AXIOM AUDIT (the receipt's kernel-checkability record; the prints")
    A_("run at compile time; no sorry, no new oracles introduced by this file). -/")
    for (n, s) in WINDOWS:
        tag = '%d_%d' % (n, s)
        A_(f"#print axioms B5Z.dnfDatum{tag}")
        A_(f"#print axioms B5Z.hcert{tag}_false")
        A_(f"#print axioms B5Z.headsComplete{tag}_false")
        A_(f"#print axioms B5Z.hcertA{tag}")
        A_(f"#print axioms B5Z.misclassA{tag}")
        A_(f"#print axioms B5Z.routeB{tag}_uncond")
        A_(f"#print axioms B5Z.trackInvC{tag}_uncond")
    A_("#print axioms B5Z.trackInvC_uncond_conj")
    A_("")

A_("end B5Z")
A_("")

# ------------------------------------------------------------------ write
out = '\n'.join(L) + '\n'
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(out)
print(f'wrote {OUT} ({len(out)} bytes, {out.count(chr(10))} lines)')
