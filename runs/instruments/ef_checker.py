#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
ef_checker.py -- Move 4 prototype: the EF-proof-object checker.

WHAT THIS IS
------------
Move 4 of the decode P-vs-NP research program (TETHER_VPVNP_TRANSFER_RECORD.md,
run 194 residual "(iv) Move 4 (the EF-proof-object checker)"; run 194 partial
"(iii) the S1_2 provability bridge (Move 4)").  The program's key conditional
statements -- the S^1_2/EF bridge bound, the EF-provable witnessing condition in
the Pich-Santhanam corridor (arXiv 2312.08163), the feasible-antichecker
premises -- currently rest on BELIEFS of the shape "S^1_2 proves it".  Move 4
turns that belief into a MECHANICAL CERTIFICATE-QUESTION: an explicit
proof-object is either checkable, line by line, or the premise stays open.

In the standard Buss correspondence, poly-size extended-Frege (EF) derivations
are the propositional currency of S^1_2; so the right instrument shape for the
S^1_2-provability premise is a mechanical EF-derivation checker.  This file is
that instrument, at toy propositional scale:

  1. A SMALL, EXPLICIT, JSON-serializable proof-object format: a list of lines,
     each line deriving one sequent  antecedent |- succedent  over propositional
     formulas built from named atoms with connectives not/and/or/imp/iff.
     Rule set (classic EF presentation):
       - TAUT : any tautological sequent (instances of propositional tautologies),
                verified by truth table over the sequent's atoms;
       - EXT  : extension-atom introduction,  |- (x <-> D):  x must be a FRESH
                atom (not occurring in any earlier sequent, nor in D), defined
                at most once, never circularly -- the conservative-extension
                discipline in miniature;
       - WEAK : weakening (both sides, set-superset);
       - MP   : modus ponens on bare theorems:  |- A,  |- (A -> B)  gives |- B;
       - CUT  : cut:  G |- D, A   and   A, G' |- D'   give  G, G' |- (D minus A), D'.
     Every inference line carries its CLAIMED conclusion sequent; the checker
     recomputes the forced conclusion and demands EXACT equality.  Anything
     malformed -- unknown kind, unknown field, bad index, forward or self
     reference, non-tautological "axiom", non-fresh or circular extension atom,
     mismatched conclusion -- is REJECTED with the precise reason.  Fail closed.

  2. check_proof(obj) -> (ok, reason)  and the full certificate-question
     proves(obj, target) -> (ok, reason):  is this a valid derivation whose last
     line is exactly |- target?

WHAT THIS DOES NOT DO
---------------------
It does NOT prove anything about real EF, about S^1_2, or about P vs NP.
 - No translation of S^1_2 arithmetic into EF; no claim about the Buss
   correspondence itself.
 - No proof-size accounting: p-boundedness of EF (the Krajicek-Razborov
   conjecture and the program's actual open premise) is a SIZE statement, and
   this checker measures only well-formedness, not size asymptotics.
 - The tautology instance-check is capped (<= 16 atoms, formula node/depth
   caps); beyond the cap the checker refuses, it does not guess.
 - At toy scale the extension atom is an abbreviation convenience, not a
   necessity; nothing here demonstrates EF's expressive power.
 - check_proof(obj) == True is a certificate ABOUT THE OBJECT (it is a valid
   derivation under the stated rule set), never a verdict on P vs NP and never
   a promotion of an agent flag: per reverser_flag_notice.md this output is a
   filter / instrument, and the four frontier premises stay frontier-priced.

Style: pure Python stdlib, single file.  `python ef_checker.py` runs the
self-tests and the toy demo (one valid derivation, two corrupted variants).
"""

import itertools
import json
import re

__all__ = [
    "ProofFormatError",
    "check_proof",
    "proves",
    "proof_to_json",
    "proof_from_json",
    "formula_to_str",
    "sequent_to_str",
]

# ---------------------------------------------------------------------------
# fail-closed caps (the checker refuses rather than approximates)
# ---------------------------------------------------------------------------
MAX_LINES = 4096            # proof-object length cap
MAX_FORMULA_NODES = 512     # per-formula node cap
MAX_FORMULA_DEPTH = 64      # per-formula depth cap
MAX_TT_ATOMS = 16           # truth-table instance check: <= 2**16 assignments

_ATOM_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")

_CONNECTIVE_ARITY = {"not": 1, "and": 2, "or": 2, "imp": 2, "iff": 2}

# strict per-kind field schemas: extra or missing fields are rejected
_LINE_SCHEMAS = {
    "TAUT": {"kind", "seq"},
    "EXT": {"kind", "atom", "def", "seq"},
    "WEAK": {"kind", "from", "seq"},
    "MP": {"kind", "a", "b", "seq"},
    "CUT": {"kind", "a", "b", "cut", "seq"},
}
_TOP_KEYS = {"title", "lines"}

_SEQ_KEYS = {"ant", "suc"}


class ProofFormatError(Exception):
    """Raised for any malformed input; the checker rejects (fails closed)."""


# ---------------------------------------------------------------------------
# formulas
# ---------------------------------------------------------------------------
# JSON form:  ["atom", name] | ["not", f] | ["and", f, g] | ["or", f, g]
#             | ["imp", f, g] | ["iff", f, g]
# Internal canonical form: immutable nested tuples.

def parse_formula(obj, depth=0):
    """Validate a JSON formula and return its canonical tuple form."""
    if not isinstance(obj, list) or not obj:
        raise ProofFormatError("formula must be a non-empty list")
    if depth > MAX_FORMULA_DEPTH:
        raise ProofFormatError("formula depth exceeds cap (%d)" % MAX_FORMULA_DEPTH)
    tag = obj[0]
    if not isinstance(tag, str):
        raise ProofFormatError("formula tag must be a string, got %r" % (tag,))
    if tag == "atom":
        if len(obj) != 2:
            raise ProofFormatError('atom node must be exactly ["atom", name]')
        name = obj[1]
        if not isinstance(name, str) or not _ATOM_NAME.match(name):
            raise ProofFormatError("invalid atom name %r" % (name,))
        return ("atom", name)
    arity = _CONNECTIVE_ARITY.get(tag)
    if arity is None:
        raise ProofFormatError("unknown formula tag %r" % (tag,))
    if len(obj) != 1 + arity:
        raise ProofFormatError(
            "connective %r expects %d subformula(s), got %d" % (tag, arity, len(obj) - 1))
    return (tag,) + tuple(parse_formula(sub, depth + 1) for sub in obj[1:])


def count_nodes(f):
    if f[0] == "atom":
        return 1
    return 1 + sum(count_nodes(s) for s in f[1:])


def atoms_of(f):
    if f[0] == "atom":
        return {f[1]}
    out = set()
    for s in f[1:]:
        out |= atoms_of(s)
    return out


def eval_formula(f, env):
    """Truth-value of formula f under assignment env (dict atom -> bool)."""
    tag = f[0]
    if tag == "atom":
        return env[f[1]]
    if tag == "not":
        return not eval_formula(f[1], env)
    a = eval_formula(f[1], env)
    b = eval_formula(f[2], env)
    if tag == "and":
        return a and b
    if tag == "or":
        return a or b
    if tag == "imp":
        return (not a) or b
    if tag == "iff":
        return a == b
    raise AssertionError("unreachable")  # parse_formula guarantees the tag


def formula_to_str(f):
    tag = f[0]
    if tag == "atom":
        return f[1]
    if tag == "not":
        return "!(" + formula_to_str(f[1]) + ")"
    op = {"and": " & ", "or": " | ", "imp": " -> ", "iff": " <-> "}[tag]
    return "(" + formula_to_str(f[1]) + op + formula_to_str(f[2]) + ")"


# ---------------------------------------------------------------------------
# sequents
# ---------------------------------------------------------------------------
# JSON form:  {"ant": [formula, ...], "suc": [formula, ...]}
# Interpretation: (AND of antecedent) -> (OR of succedent), i.e. the classical
# sequent reading.  Set semantics: order and multiplicity are irrelevant
# (contraction is baked in; see design notes at the bottom of this file).

def parse_sequent(obj, lineno):
    if not isinstance(obj, dict) or set(obj) != _SEQ_KEYS:
        raise ProofFormatError(
            "line %d: 'seq' must be a dict with exactly keys 'ant' and 'suc'" % lineno)
    out = []
    for key in ("ant", "suc"):
        if not isinstance(obj[key], list):
            raise ProofFormatError("line %d: 'seq.%s' must be a list of formulas" % (lineno, key))
        forms = []
        for f in obj[key]:
            g = parse_formula(f)
            if count_nodes(g) > MAX_FORMULA_NODES:
                raise ProofFormatError(
                    "line %d: formula in 'seq.%s' exceeds node cap (%d)"
                    % (lineno, key, MAX_FORMULA_NODES))
            forms.append(g)
        out.append(frozenset(forms))
    return out[0], out[1]


def sequent_to_str(ant, suc):
    a = ", ".join(sorted(formula_to_str(f) for f in ant))
    s = ", ".join(sorted(formula_to_str(f) for f in suc))
    left = (a + " ") if a else ""
    right = s if s else "(empty)"
    return left + "|- " + right


def tautology_status(ant, suc):
    """(ok, detail).  ok iff (AND ant) -> (OR suc) holds on every assignment.

    The instance check is decidable and cheap because formulas are size-capped;
    past the atom cap the check REFUSES (fail-closed) rather than sampling.
    """
    atoms = set()
    for f in ant:
        atoms |= atoms_of(f)
    for f in suc:
        atoms |= atoms_of(f)
    atoms = sorted(atoms)
    if len(atoms) > MAX_TT_ATOMS:
        return False, ("instance-check refused: %d atoms > cap %d (fail-closed)"
                       % (len(atoms), MAX_TT_ATOMS))
    for bits in itertools.product((False, True), repeat=len(atoms)):
        env = dict(zip(atoms, bits))
        ant_true = all(eval_formula(f, env) for f in ant)
        suc_false = all(not eval_formula(f, env) for f in suc)
        if ant_true and suc_false:
            bad = ", ".join("%s=%s" % (a, "1" if env[a] else "0") for a in atoms)
            return False, "counterexample assignment: " + (bad if bad else "(empty assignment)")
    return True, ""


# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------

def _line_index(val, n_derived, lineno, field):
    if isinstance(val, bool) or not isinstance(val, int):
        raise ProofFormatError(
            "line %d: '%s' must be an integer line index, got %r" % (lineno, field, val))
    if val < 0 or val >= n_derived:
        raise ProofFormatError(
            "line %d: '%s' index %d is not an earlier line (valid: 0..%d)"
            % (lineno, field, val, n_derived - 1))
    return val


# ---------------------------------------------------------------------------
# the checker
# ---------------------------------------------------------------------------

def check_proof(obj):
    """Check an EF proof-object.  Returns (ok, reason); reason == "" iff ok.

    ok is a certificate ABOUT THE OBJECT only: the object is a well-formed
    derivation under the stated rule set.  It is never a P-vs-NP verdict.
    """
    try:
        return _check_proof_body(obj)
    except ProofFormatError as e:
        return False, str(e)
    except Exception as e:  # fail closed on anything unexpected
        return False, "unexpected checker error (fail-closed): %r" % (e,)


def _check_proof_body(obj):
    if not isinstance(obj, dict):
        raise ProofFormatError("proof object must be a dict")
    extra = set(obj) - _TOP_KEYS
    if extra:
        raise ProofFormatError("unknown top-level key(s): %s" % sorted(extra))
    lines = obj.get("lines")
    if not isinstance(lines, list) or not lines:
        raise ProofFormatError("proof object must carry a non-empty 'lines' list")
    if len(lines) > MAX_LINES:
        raise ProofFormatError("too many lines (%d > cap %d)" % (len(lines), MAX_LINES))

    derived = []        # canonical sequents derived so far: (ant, suc) frozensets
    defined = {}        # extension atom -> defining formula (canonical tuple)
    used_atoms = set()  # atoms occurring in any sequent derived so far

    for idx, line in enumerate(lines):
        lineno = idx + 1
        if not isinstance(line, dict):
            raise ProofFormatError("line %d: must be a dict" % lineno)
        kind = line.get("kind")
        if not isinstance(kind, str) or kind not in _LINE_SCHEMAS:
            raise ProofFormatError("line %d: unknown rule kind %r" % (lineno, kind))
        fields = set(line)
        want = _LINE_SCHEMAS[kind]
        if fields != want:
            raise ProofFormatError(
                "line %d (%s): field set %s != required %s"
                % (lineno, kind, sorted(fields), sorted(want)))
        ant, suc = parse_sequent(line["seq"], lineno)

        if kind == "TAUT":
            ok, detail = tautology_status(ant, suc)
            if not ok:
                raise ProofFormatError(
                    "line %d (TAUT): sequent is not a tautology instance (%s); got %s"
                    % (lineno, detail, sequent_to_str(ant, suc)))

        elif kind == "EXT":
            atom_name = line["atom"]
            if not isinstance(atom_name, str) or not _ATOM_NAME.match(atom_name):
                raise ProofFormatError(
                    "line %d (EXT): invalid extension-atom name %r" % (lineno, atom_name))
            dform = parse_formula(line["def"])
            if count_nodes(dform) > MAX_FORMULA_NODES:
                raise ProofFormatError(
                    "line %d (EXT): defining formula exceeds node cap (%d)"
                    % (lineno, MAX_FORMULA_NODES))
            want_suc = frozenset({("iff", ("atom", atom_name), dform)})
            if ant or suc != want_suc:
                raise ProofFormatError(
                    "line %d (EXT): conclusion must be exactly |- (%s <-> %s); got %s"
                    % (lineno, atom_name, formula_to_str(dform), sequent_to_str(ant, suc)))
            if atom_name in defined:
                raise ProofFormatError(
                    "line %d (EXT): atom '%s' already defined at an earlier line"
                    % (lineno, atom_name))
            if atom_name in atoms_of(dform):
                raise ProofFormatError(
                    "line %d (EXT): circular definition -- atom '%s' occurs in its own "
                    "defining formula" % (lineno, atom_name))
            if atom_name in used_atoms:
                raise ProofFormatError(
                    "line %d (EXT): atom '%s' is not fresh -- it occurs in an earlier "
                    "sequent" % (lineno, atom_name))
            defined[atom_name] = dform

        elif kind == "WEAK":
            i = _line_index(line["from"], len(derived), lineno, "from")
            pant, psuc = derived[i]
            if not (pant <= ant and psuc <= suc):
                raise ProofFormatError(
                    "line %d (WEAK): conclusion must weaken premise %d (%s); got %s"
                    % (lineno, i + 1, sequent_to_str(pant, psuc), sequent_to_str(ant, suc)))

        elif kind == "MP":
            i = _line_index(line["a"], len(derived), lineno, "a")
            j = _line_index(line["b"], len(derived), lineno, "b")
            ant_i, suc_i = derived[i]
            ant_j, suc_j = derived[j]
            if ant_i or len(suc_i) != 1:
                raise ProofFormatError(
                    "line %d (MP): premise %d must be a bare sequent |- A; got %s"
                    % (lineno, i + 1, sequent_to_str(ant_i, suc_i)))
            major = next(iter(suc_i))
            if ant_j or len(suc_j) != 1:
                raise ProofFormatError(
                    "line %d (MP): premise %d must be a bare sequent |- (A -> B); got %s"
                    % (lineno, j + 1, sequent_to_str(ant_j, suc_j)))
            imp = next(iter(suc_j))
            if imp[0] != "imp":
                raise ProofFormatError(
                    "line %d (MP): premise %d's formula is not an implication: %s"
                    % (lineno, j + 1, formula_to_str(imp)))
            if imp[1] != major:
                raise ProofFormatError(
                    "line %d (MP): implication's antecedent %s does not match premise %d's "
                    "formula %s" % (lineno, formula_to_str(imp[1]), i + 1, formula_to_str(major)))
            minor = imp[2]
            if ant or suc != frozenset({minor}):
                raise ProofFormatError(
                    "line %d (MP): conclusion must be exactly |- %s; got %s"
                    % (lineno, formula_to_str(minor), sequent_to_str(ant, suc)))

        elif kind == "CUT":
            i = _line_index(line["a"], len(derived), lineno, "a")
            j = _line_index(line["b"], len(derived), lineno, "b")
            cform = parse_formula(line["cut"])
            if count_nodes(cform) > MAX_FORMULA_NODES:
                raise ProofFormatError(
                    "line %d (CUT): cut formula exceeds node cap (%d)"
                    % (lineno, MAX_FORMULA_NODES))
            ant_i, suc_i = derived[i]
            ant_j, suc_j = derived[j]
            if cform not in suc_i:
                raise ProofFormatError(
                    "line %d (CUT): cut formula %s does not occur in premise %d's succedent "
                    "(%s)" % (lineno, formula_to_str(cform), i + 1, sequent_to_str(ant_i, suc_i)))
            if cform not in ant_j:
                raise ProofFormatError(
                    "line %d (CUT): cut formula %s does not occur in premise %d's antecedent "
                    "(%s)" % (lineno, formula_to_str(cform), j + 1, sequent_to_str(ant_j, suc_j)))
            forced = (ant_i | ant_j, (suc_i - {cform}) | suc_j)
            if (ant, suc) != forced:
                raise ProofFormatError(
                    "line %d (CUT): conclusion must be exactly %s; got %s"
                    % (lineno, sequent_to_str(*forced), sequent_to_str(ant, suc)))

        else:  # pragma: no cover -- schema check above makes this unreachable
            raise AssertionError("unreachable kind %r" % (kind,))

        derived.append((ant, suc))
        for f in ant | suc:
            used_atoms |= atoms_of(f)

    return True, ""


def proves(obj, target_json):
    """The full certificate-question: is obj a valid derivation whose last line
    is exactly |- target?  Returns (ok, reason)."""
    ok, reason = check_proof(obj)
    if not ok:
        return False, reason
    lines = obj.get("lines") or []
    ant, suc = parse_sequent(lines[-1]["seq"], len(lines))
    target = parse_formula(target_json)
    if count_nodes(target) > MAX_FORMULA_NODES:
        return False, "target formula exceeds node cap (%d)" % MAX_FORMULA_NODES
    if ant or suc != frozenset({target}):
        return False, ("proof is valid but its last line is %s, not |- %s"
                       % (sequent_to_str(ant, suc), formula_to_str(target)))
    return True, ""


# ---------------------------------------------------------------------------
# serialization helpers
# ---------------------------------------------------------------------------

def proof_to_json(obj, indent=2):
    """Serialize a proof-object (the format is plain JSON-able dicts/lists)."""
    return json.dumps(obj, indent=indent)


def proof_from_json(text):
    obj = json.loads(text)
    if not isinstance(obj, dict):
        raise ProofFormatError("JSON proof must decode to a dict")
    return obj


# ---------------------------------------------------------------------------
# toy demo + self-tests
# ---------------------------------------------------------------------------

def _demo_proof():
    """A valid EF derivation using the extension atom x := (a & b).

    Lines (0-based):
      0 EXT   |- (x <-> (a & b))                       the abbreviation
      1 TAUT  |- ((x <-> (a & b)) -> (x -> (a & b)))
      2 MP    |- (x -> (a & b))                        unfolding, forward
      3 TAUT  |- ((x <-> (a & b)) -> ((a & b) -> x))
      4 MP    |- ((a & b) -> x)                        unfolding, backward
      5 TAUT  (x <-> (a & b)) |- (x -> (a & b))        tautological sequent
      6 CUT   (x <-> (a & b)) |- (x -> (a & b))        cut demo (left premise 0)
      7 WEAK  |- ((a & b) -> x), r                     weakening demo
      8 TAUT  |- ((x -> (a & b)) -> (!(a & b) -> !x))  contraposition instance
      9 MP    |- (!(a & b) -> !x)                      the headline theorem
    """
    xiff = ["iff", ["atom", "x"], ["and", ["atom", "a"], ["atom", "b"]]]
    xd = ["and", ["atom", "a"], ["atom", "b"]]
    x_imp_d = ["imp", ["atom", "x"], xd]
    d_imp_x = ["imp", xd, ["atom", "x"]]
    contra = ["imp", x_imp_d, ["imp", ["not", xd], ["not", ["atom", "x"]]]]
    contra_minor = contra[2]  # the contrapositive consequent: !(a & b) -> !x
    return {
        "title": "demo: extension atom x := (a & b); unfolding both ways + contrapositive",
        "lines": [
            {"kind": "EXT", "atom": "x", "def": xd,
             "seq": {"ant": [], "suc": [xiff]}},                                   # 0
            {"kind": "TAUT", "seq": {"ant": [], "suc": [["imp", xiff, x_imp_d]]}},  # 1
            {"kind": "MP", "a": 0, "b": 1,
             "seq": {"ant": [], "suc": [x_imp_d]}},                                # 2
            {"kind": "TAUT", "seq": {"ant": [], "suc": [["imp", xiff, d_imp_x]]}},  # 3
            {"kind": "MP", "a": 0, "b": 3,
             "seq": {"ant": [], "suc": [d_imp_x]}},                                # 4
            {"kind": "TAUT", "seq": {"ant": [xiff], "suc": [x_imp_d]}},            # 5
            {"kind": "CUT", "a": 0, "b": 5, "cut": xiff,
             "seq": {"ant": [xiff], "suc": [x_imp_d]}},                            # 6
            {"kind": "WEAK", "from": 4,
             "seq": {"ant": [], "suc": [d_imp_x, ["atom", "r"]]}},                 # 7
            {"kind": "TAUT", "seq": {"ant": [], "suc": [contra]}},                  # 8
            {"kind": "MP", "a": 2, "b": 8,
             "seq": {"ant": [], "suc": [contra_minor]}},                           # 9
        ],
    }


def _corrupt_wrong_equation():
    """Same derivation, but line 1 asserts the WRONG extension-equation
    (x <-> (a | b)) while the recorded defining formula is (a & b)."""
    p = _demo_proof()
    lines = [dict(l) for l in p["lines"]]
    lines[0] = {
        "kind": "EXT",
        "atom": "x",
        "def": ["and", ["atom", "a"], ["atom", "b"]],
        "seq": {"ant": [],
                "suc": [["iff", ["atom", "x"],
                         ["or", ["atom", "a"], ["atom", "b"]]]]},
    }
    return {"title": "corrupt: wrong extension-equation asserted at line 1",
            "lines": lines}


def _corrupt_bad_cut():
    """Same derivation, but line 3 cuts against a BARE tautology |- (...) --
    a non-sequent for cut: the cut formula is not in its (empty) antecedent."""
    p = _demo_proof()
    lines = [dict(l) for l in p["lines"]]
    xiff = ["iff", ["atom", "x"], ["and", ["atom", "a"], ["atom", "b"]]]
    x_imp_d = ["imp", ["atom", "x"], ["and", ["atom", "a"], ["atom", "b"]]]
    lines[2] = {"kind": "CUT", "a": 0, "b": 1, "cut": xiff,
                "seq": {"ant": [], "suc": [x_imp_d]}}
    return {"title": "corrupt: cut on a non-sequent (premise 2 has empty antecedent)",
            "lines": lines}


def _self_tests():
    """Fail-closed regression tests.  Returns the count of passing tests."""
    n = 0

    def expect_reject(obj, fragment):
        nonlocal n
        ok, reason = check_proof(obj)
        assert not ok, "expected rejection, got ok (%r)" % (reason,)
        assert fragment.lower() in reason.lower(), \
            "reason %r lacks fragment %r" % (reason, fragment)
        n += 1

    def expect_accept(obj):
        nonlocal n
        ok, reason = check_proof(obj)
        assert ok, "expected acceptance, rejected: %r" % (reason,)
        n += 1

    # the demo proof itself
    expect_accept(_demo_proof())
    # JSON round-trip of the demo proof
    expect_accept(proof_from_json(proof_to_json(_demo_proof())))
    # proves(): the demo's last line is |- (!(a & b) -> !x)
    ok, reason = proves(_demo_proof(),
                        ["imp", ["not", ["and", ["atom", "a"], ["atom", "b"]]],
                         ["not", ["atom", "x"]]])
    assert ok, reason
    n += 1
    ok, reason = proves(_demo_proof(), ["atom", "x"])   # not the last line
    assert not ok and "last line" in reason
    n += 1

    # empty proof
    expect_reject({"lines": []}, "non-empty")
    # unknown top-level key
    p = _demo_proof()
    bad = dict(p)
    bad["extra"] = 1
    expect_reject(bad, "unknown top-level")
    # unknown rule kind
    bad = {"lines": [{"kind": "AXIOM", "seq": {"ant": [], "suc": [["atom", "p"]]}}]}
    expect_reject(bad, "unknown rule kind")
    # extra field on a line
    bad = {"lines": [{"kind": "TAUT", "note": "hi",
                      "seq": {"ant": [], "suc": [["atom", "p"]]}}]}
    expect_reject(bad, "field set")
    # malformed formula (bad arity)
    bad = {"lines": [{"kind": "TAUT",
                      "seq": {"ant": [], "suc": [["and", ["atom", "a"]]]}}]}
    expect_reject(bad, "subformula")
    # invalid atom name
    bad = {"lines": [{"kind": "TAUT",
                      "seq": {"ant": [], "suc": [["atom", "9bad"]]}}]}
    expect_reject(bad, "invalid atom name")
    # non-tautology asserted as an axiom (with counterexample reported)
    bad = {"lines": [{"kind": "TAUT",
                      "seq": {"ant": [], "suc": [["atom", "p"]]}}]}
    ok, reason = check_proof(bad)
    assert not ok and "not a tautology" in reason and "counterexample" in reason
    n += 1
    # forward reference
    xiff = ["iff", ["atom", "x"], ["atom", "p"]]
    bad = {"lines": [
        {"kind": "WEAK", "from": 1, "seq": {"ant": [], "suc": [["atom", "q"]]}},
        {"kind": "TAUT", "seq": {"ant": [], "suc": [["atom", "p"]]}},
    ]}
    expect_reject(bad, "not an earlier line")
    # non-integer index (bool is not an acceptable index)
    bad = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [], "suc": [["or", ["atom", "p"], ["not", ["atom", "p"]]]]}},
        {"kind": "WEAK", "from": True, "seq": {"ant": [], "suc": [["or", ["atom", "p"], ["not", ["atom", "p"]]]]}},
    ]}
    expect_reject(bad, "integer line index")
    # weakening that shrinks the premise
    bad = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [["atom", "p"]], "suc": [["atom", "q"], ["atom", "p"]]}},
        {"kind": "WEAK", "from": 0, "seq": {"ant": [["atom", "p"]], "suc": [["atom", "q"]]}},
    ]}
    expect_reject(bad, "must weaken")
    # MP with a non-bare premise (a tautology, but with a non-empty antecedent)
    bad = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [["atom", "p"]], "suc": [["atom", "p"]]}},
        {"kind": "MP", "a": 0, "b": 0, "seq": {"ant": [], "suc": [["atom", "p"]]}},
    ]}
    expect_reject(bad, "bare sequent")
    # MP with mismatched implication antecedent
    bad = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [],
                                 "suc": [["or", ["atom", "r"], ["not", ["atom", "r"]]]]}},
        {"kind": "TAUT", "seq": {"ant": [],
                                 "suc": [["imp", ["atom", "p"], ["atom", "p"]]]}},
        {"kind": "MP", "a": 0, "b": 1, "seq": {"ant": [], "suc": [["atom", "p"]]}},
    ]}
    expect_reject(bad, "does not match")
    # CUT conclusion mismatch
    bad = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [["atom", "p"]], "suc": [["atom", "c"], ["atom", "p"]]}},
        {"kind": "TAUT", "seq": {"ant": [["atom", "c"]], "suc": [["atom", "q"], ["atom", "c"]]}},
        {"kind": "CUT", "a": 0, "b": 1, "cut": ["atom", "c"],
         "seq": {"ant": [["atom", "p"], ["atom", "c"]],
                 "suc": [["atom", "p"], ["atom", "q"]]}},  # forced succedent also has {c}
    ]}
    expect_reject(bad, "must be exactly")
    # circular extension definition
    bad = {"lines": [{"kind": "EXT", "atom": "x",
                      "def": ["or", ["atom", "x"], ["atom", "p"]],
                      "seq": {"ant": [],
                              "suc": [["iff", ["atom", "x"],
                                       ["or", ["atom", "x"], ["atom", "p"]]]]}}]}
    expect_reject(bad, "circular")
    # duplicate extension definition
    bad = {"lines": [
        {"kind": "EXT", "atom": "x", "def": ["atom", "p"],
         "seq": {"ant": [], "suc": [["iff", ["atom", "x"], ["atom", "p"]]]}},
        {"kind": "EXT", "atom": "x", "def": ["atom", "q"],
         "seq": {"ant": [], "suc": [["iff", ["atom", "x"], ["atom", "q"]]]}},
    ]}
    expect_reject(bad, "already defined")
    # non-fresh extension atom (occurs in an earlier sequent)
    bad = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [], "suc": [["atom", "x"], ["not", ["atom", "x"]]]}},
        {"kind": "EXT", "atom": "x", "def": ["atom", "p"],
         "seq": {"ant": [], "suc": [["iff", ["atom", "x"], ["atom", "p"]]]}},
    ]}
    expect_reject(bad, "not fresh")
    # EXT conclusion not exactly the defining biconditional
    bad = {"lines": [{"kind": "EXT", "atom": "x", "def": ["atom", "p"],
                      "seq": {"ant": [], "suc": [["atom", "p"]]}}]}
    expect_reject(bad, "must be exactly")
    # atom cap: 17-atom tautology instance is REFUSED, not guessed
    def or_chain(names):
        f = ["atom", names[-1]]
        for nm in reversed(names[:-1]):
            f = ["or", ["atom", nm], f]
        return f
    names17 = ["a%d" % i for i in range(17)]
    bad = {"lines": [{"kind": "TAUT",
                      "seq": {"ant": [], "suc": [or_chain(names17)]}}]}
    ok, reason = check_proof(bad)
    assert not ok and "refused" in reason and "17" in reason
    n += 1
    # exactly at the cap: a 16-atom TAUTOLOGY instance passes the instance check
    names16 = names17[:16]
    cap_taut = ["or", ["or", ["atom", "a0"], ["not", ["atom", "a0"]]],
                or_chain(names16[1:])]
    good = {"lines": [{"kind": "TAUT",
                       "seq": {"ant": [], "suc": [cap_taut]}}]}
    expect_accept(good)
    # a legitimate cut that PASSES (both premises are tautology instances)
    good = {"lines": [
        {"kind": "TAUT", "seq": {"ant": [["atom", "q"]], "suc": [["atom", "p"], ["atom", "q"]]}},
        {"kind": "TAUT", "seq": {"ant": [["atom", "p"], ["atom", "q"]],
                                 "suc": [["atom", "p"], ["atom", "q"]]}},
        {"kind": "CUT", "a": 0, "b": 1, "cut": ["atom", "p"],
         "seq": {"ant": [["atom", "q"], ["atom", "p"]],
                 "suc": [["atom", "p"], ["atom", "q"]]}},
    ]}
    expect_accept(good)
    return n


def _main():
    print("== Move 4 prototype: EF-proof-object checker -- toy demo ==")
    print()

    # (a) the valid derivation
    ok, reason = check_proof(_demo_proof())
    print("(a) valid derivation (EXT + 3xTAUT + 3xMP + WEAK + CUT, "
          "extension atom x := (a & b))")
    print("    last line: |- (!(a & b) -> !x)   [theorem of the extension]")
    assert ok, reason
    print("    -> ACCEPTED (certificate: the OBJECT is well-formed under the rule set)")
    print()

    # (b1) corrupted: wrong extension-equation
    ok1, reason1 = check_proof(_corrupt_wrong_equation())
    print("(b1) corrupt: wrong extension-equation asserted at line 1")
    assert not ok1, "BUG: corrupt proof (b1) accepted"
    print("    -> REJECTED: %s" % reason1)
    print()

    # (b2) corrupted: cut on a non-sequent
    ok2, reason2 = check_proof(_corrupt_bad_cut())
    print("(b2) corrupt: cut on a non-sequent (premise 2 is a bare tautology, "
          "empty antecedent)")
    assert not ok2, "BUG: corrupt proof (b2) accepted"
    print("    -> REJECTED: %s" % reason2)
    print()

    # self-tests
    passed = _self_tests()
    print("self-tests: %d passed / 0 failed" % passed)
    print()
    print("SUMMARY")
    print("  (a)  valid EF derivation:            ACCEPTED")
    print("  (b1) wrong extension-equation:       REJECTED -- %s" % reason1)
    print("  (b2) cut on a non-sequent:           REJECTED -- %s" % reason2)
    print("  No P vs NP claim: check_proof certifies the proof-OBJECT only;")
    print("  per reverser_flag_notice.md this instrument output is a filter,")
    print("  never a verdict.  The four frontier premises stay frontier-priced.")


if __name__ == "__main__":
    _main()
